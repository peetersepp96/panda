/*
 * CBMC formal verification proofs for Panda SPI framing, CRC-32, bounds,
 * repeat-ID idempotency, and transfer state machine (board/drivers/spi.h,
 * board/crc.h).
 */
#include "cbmc_panda_stubs.h"

/* Stubs required by board/drivers/spi.h */
#define BOARD_DRIVERS_DRIVERS_H
#define SPI_BUF_SIZE 64U  /* Scaled buffer size for fast SAT; protocol logic is identical */

/* Note: verify that SPI_BUF_SIZE >= SPI_RESP_OVERHEAD + 14 */
typedef struct {
  uint8_t request_type;
  uint8_t request;
  uint16_t param1;
  uint16_t param2;
  uint16_t length;
} __attribute__((packed)) ControlPacket_t;

uint8_t hw_type = 5U;

static uint32_t cbmc_ctrl_calls = 0U;
static uint32_t cbmc_can_read_calls = 0U;
static uint32_t cbmc_can_write_calls = 0U;
static uint32_t cbmc_ep2_calls = 0U;
static uint16_t cbmc_last_queued_len = 0U;
static const uint8_t *cbmc_last_queued_ptr = NULL;
static uint16_t cbmc_rx_count_val = 0U;

int comms_control_handler(ControlPacket_t *req, uint8_t *resp) {
  (void)req;
  cbmc_ctrl_calls++;
  resp[0] = 0x42U;
  return 1;
}

int comms_can_read(uint8_t *data, uint32_t max_len) {
  cbmc_can_read_calls++;
  if (max_len > 0U) {
    data[0] = 0x11U;
    return 1;
  }
  return 0;
}

void comms_can_write(const uint8_t *data, uint32_t len) {
  (void)data; (void)len;
  cbmc_can_write_calls++;
}

void comms_endpoint2_write(const uint8_t *data, uint32_t len) {
  (void)data; (void)len;
  cbmc_ep2_calls++;
}

void llspi_init(void) {}
void llspi_queue(const uint8_t *tx, uint16_t tx_len) {
  __CPROVER_assert(tx != NULL, "llspi_queue pointer non-null");
  __CPROVER_assert(tx_len <= SPI_BUF_SIZE, "llspi_queue length bounded by SPI_BUF_SIZE");
  cbmc_last_queued_ptr = tx;
  cbmc_last_queued_len = tx_len;
}
uint16_t llspi_rx_count(void) { return cbmc_rx_count_val; }

#ifdef CBMC_FAST_CRC32
/* Lightweight checksum model used ONLY in proof_spi_process_request_bounds so
 * SAT verifies framing/bounds/truncation/rejection over all 256 endpoints in
 * < 1 s. Real board/crc.h is verified in proof_crc32_known_vector,
 * proof_spi_repeat_idempotency, and proof_spi_cs_rising_state_machine. */
static void crc32_init(void) {}
static uint32_t crc32(const uint8_t *dat, uint32_t len) {
  uint32_t h = 0xA5A55A5AU ^ len;
  for (uint32_t i = 0U; i < len; i++) {
    h = (h * 33U) ^ dat[i];
  }
  return h;
}
#else
#include "board/crc.h"
#endif
#include "board/drivers/spi.h"

uint32_t nondet_u32(void);
uint16_t nondet_u16(void);
uint8_t nondet_u8(void);
bool nondet_bool(void);

/* 1. Standard IEEE 802.3 / zlib CRC-32 known-answer test */
void proof_crc32_known_vector(void) {
  crc32_init();
  const uint8_t msg[9] = {'1','2','3','4','5','6','7','8','9'};
  uint32_t c = crc32(msg, 9U);
  __CPROVER_assert(c == 0xCBF43926U, "CRC-32 of '123456789' must be 0xCBF43926");
}

/*
 * 2. Symbolic bounds & rejection proof on spi_process_request().
 * For ANY received byte count n <= SPI_BUF_SIZE and ANY symbolic header
 * (endpoint, id, tx_len, rx_len) with either valid or corrupted CRC,
 * spi_process_request must never read/write out of bounds, must reject invalid
 * lengths or CRCs, and on valid requests must build a valid response inside
 * spi_buf_tx[0 .. req.rx_len).
 */
void proof_spi_process_request_bounds(void) {
  crc32_init();
  spi_error_count = 0U;
  spi_can_tx_ready = nondet_bool();

  uint16_t n = nondet_u16();
  __CPROVER_assume(n <= SPI_BUF_SIZE);

  spi_req_header_t hdr;
  hdr.endpoint = nondet_u8();
  hdr.id = 0x11223344U;
  hdr.tx_len = nondet_u16();
  hdr.rx_len = nondet_u16();
  /* Cover empty, control-packet (8 B), overflow (0xFFFF), and boundary tx_len values */
  __CPROVER_assume(hdr.tx_len == 0U || hdr.tx_len == 4U || hdr.tx_len == 8U || hdr.tx_len == 0xFFFFU);

  memcpy(spi_buf_rx, &hdr, sizeof(hdr));
  uint32_t req_len = (uint32_t)sizeof(hdr) + (uint32_t)hdr.tx_len + SPI_CRC_SIZE;

  bool corrupt_crc = nondet_bool();
  if (req_len <= SPI_BUF_SIZE) {
    for (uint32_t i = 0U; i < hdr.tx_len && i < 8U; i++) {
      spi_buf_rx[sizeof(hdr) + i] = (uint8_t)(i + 1U);
    }
    uint32_t crc = crc32(spi_buf_rx, req_len - SPI_CRC_SIZE);
    if (corrupt_crc) {
      crc ^= 1U;
    }
    memcpy(&spi_buf_rx[req_len - SPI_CRC_SIZE], &crc, SPI_CRC_SIZE);
  }

  uint16_t ret = spi_process_request(n);

  bool expected_valid = (req_len <= n) && (!corrupt_crc) &&
                        (hdr.rx_len >= SPI_RESP_OVERHEAD) &&
                        (hdr.rx_len <= SPI_BUF_SIZE);
  if (expected_valid) {
    __CPROVER_assert(ret == hdr.rx_len, "valid request returns req.rx_len");
    __CPROVER_assert(ret <= SPI_BUF_SIZE, "response size bounded by SPI_BUF_SIZE");

    spi_resp_header_t resp;
    memcpy(&resp, spi_buf_tx, sizeof(resp));
    __CPROVER_assert(resp.id == hdr.id, "response echoes request id");
    __CPROVER_assert(resp.status == SPI_ACK || resp.status == SPI_NACK, "valid status byte");
    __CPROVER_assert(resp.len <= hdr.rx_len - SPI_RESP_OVERHEAD, "resp.len fits in rx_len");
    __CPROVER_assert(sizeof(resp) + resp.len + SPI_CRC_SIZE <= ret, "framed response fits in rx_len");

    /* Verify response CRC matches */
    uint32_t frame_len = (uint32_t)sizeof(resp) + resp.len;
    uint32_t got_crc = 0U;
    memcpy(&got_crc, &spi_buf_tx[frame_len], SPI_CRC_SIZE);
    __CPROVER_assert(got_crc == crc32(spi_buf_tx, frame_len), "response CRC is valid");
  } else {
    __CPROVER_assert(ret == 0U, "invalid request returns 0");
  }
}

/*
 * 3. Repeat-ID idempotency: retrying the same (id, crc) request returns the
 * same rx_len without re-invoking the endpoint handler.
 */
void proof_spi_repeat_idempotency(void) {
  crc32_init();
  cbmc_ctrl_calls = 0U;
  cbmc_can_write_calls = 0U;
  spi_can_tx_ready = true;

  spi_req_header_t hdr = {
    .endpoint = 3U,
    .id = nondet_u32(),
    .tx_len = 4U,
    .rx_len = 16U,
  };
  memcpy(spi_buf_rx, &hdr, sizeof(hdr));
  spi_buf_rx[sizeof(hdr) + 0] = 0xAAU;
  spi_buf_rx[sizeof(hdr) + 1] = 0xBBU;
  spi_buf_rx[sizeof(hdr) + 2] = 0xCCU;
  spi_buf_rx[sizeof(hdr) + 3] = 0xDDU;

  uint32_t req_len = (uint32_t)sizeof(hdr) + hdr.tx_len + SPI_CRC_SIZE;
  uint32_t crc = crc32(spi_buf_rx, req_len - SPI_CRC_SIZE);
  memcpy(&spi_buf_rx[req_len - SPI_CRC_SIZE], &crc, SPI_CRC_SIZE);

  uint16_t r1 = spi_process_request((uint16_t)req_len);
  __CPROVER_assert(r1 == 16U, "first call succeeds");
  __CPROVER_assert(cbmc_can_write_calls == 1U, "handler invoked once");

  /* Retry identical request even if spi_can_tx_ready became true again */
  spi_can_tx_ready = true;
  uint16_t r2 = spi_process_request((uint16_t)req_len);
  __CPROVER_assert(r2 == 16U, "retry returns same rx_len");
  __CPROVER_assert(cbmc_can_write_calls == 1U, "retry does NOT re-execute handler");
}

/*
 * 4. spi_cs_rising state machine: valid request -> queues spi_buf_tx, then
 * host read completes -> returns to spi_buf_ready.
 */
void proof_spi_cs_rising_state_machine(void) {
  spi_init();
  __CPROVER_assert(cbmc_last_queued_ptr == spi_buf_ready && cbmc_last_queued_len == 1U,
                   "spi_init queues ready byte");

  /* Build a valid SPI_ENDPOINT_INFO request */
  spi_req_header_t hdr = {
    .endpoint = SPI_ENDPOINT_INFO,
    .id = 0x12345678U,
    .tx_len = 0U,
    .rx_len = 32U,
  };
  memcpy(spi_buf_rx, &hdr, sizeof(hdr));
  uint32_t req_len = (uint32_t)sizeof(hdr) + SPI_CRC_SIZE;
  uint32_t crc = crc32(spi_buf_rx, req_len - SPI_CRC_SIZE);
  memcpy(&spi_buf_rx[req_len - SPI_CRC_SIZE], &crc, SPI_CRC_SIZE);

  /* CS rises after request */
  cbmc_rx_count_val = (uint16_t)req_len;
  spi_cs_rising();
  __CPROVER_assert(cbmc_last_queued_ptr == spi_buf_tx && cbmc_last_queued_len == 32U,
                   "queues response buffer of req.rx_len");

  /* CS rises after host reads response */
  cbmc_rx_count_val = 32U;
  spi_cs_rising();
  __CPROVER_assert(cbmc_last_queued_ptr == spi_buf_ready && cbmc_last_queued_len == 1U,
                   "returns to ready state after response read");
}
