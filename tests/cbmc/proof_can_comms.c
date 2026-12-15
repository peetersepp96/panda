/*
 * CBMC formal verification proofs for Panda CAN USB/SPI stream chunking and
 * reassembly (board/can_comms.h).
 */
#include "cbmc_panda_stubs.h"

/* Track packets sent by comms_can_write -> can_send */
static uint32_t cbmc_sent_count = 0U;
static CANPacket_t cbmc_last_sent;
static uint8_t cbmc_last_sent_bus = 0xFFU;

/* Small ring buffer for comms_can_read verification */
typedef struct {
  volatile uint32_t w_ptr;
  volatile uint32_t r_ptr;
  uint32_t fifo_size;
  CANPacket_t *elems;
} can_ring;

static CANPacket_t rx_backing[4];
can_ring can_rx_q = { .w_ptr = 0U, .r_ptr = 0U, .fifo_size = 4U, .elems = rx_backing };

bool can_pop(can_ring *q, CANPacket_t *elem) {
  if (q->w_ptr != q->r_ptr) {
    *elem = q->elems[q->r_ptr];
    q->r_ptr = ((q->r_ptr + 1U) == q->fifo_size) ? 0U : (q->r_ptr + 1U);
    return true;
  }
  return false;
}

bool can_push(can_ring *q, const CANPacket_t *elem) {
  uint32_t next = ((q->w_ptr + 1U) == q->fifo_size) ? 0U : (q->w_ptr + 1U);
  if (next != q->r_ptr) {
    q->elems[q->w_ptr] = *elem;
    q->w_ptr = next;
    return true;
  }
  return false;
}

bool can_tx_check_min_slots_free(uint32_t min) { (void)min; return true; }
void can_tx_comms_resume_usb(void) {}
void can_tx_comms_resume_spi(void) {}

void can_send(CANPacket_t *to_push, uint8_t bus_number, bool skip_tx_hook) {
  __CPROVER_assert(!skip_tx_hook, "comms_can_write must never bypass safety_tx_hook");
  cbmc_sent_count++;
  cbmc_last_sent = *to_push;
  cbmc_last_sent_bus = bus_number;
}

void refresh_can_tx_slots_available(void);

#include "board/can_comms.h"

uint32_t nondet_u32(void);
uint8_t nondet_u8(void);

/* 1. Two-chunk CAN / CAN-FD packet reassembly across any split point */
void proof_comms_can_write_reassembly(void) {
  comms_can_reset();
  cbmc_sent_count = 0U;

  CANPacket_t orig = {0};
  uint8_t dlc = nondet_u8();
  __CPROVER_assume(dlc <= 15U);
  orig.data_len_code = dlc;
  orig.bus = nondet_u8() & 0x7U;
  orig.fd = nondet_u8() & 0x1U;
  orig.addr = nondet_u32() & 0x7FFU;
  orig.checksum = nondet_u8();

  uint32_t payload_len = dlc_to_len[dlc];
  uint32_t pckt_len = CANPACKET_HEAD_SIZE + payload_len;
  __CPROVER_assert(pckt_len <= sizeof(can_write_buffer.data), "packet fits in asm_buffer");

  if (payload_len > 0U) {
    orig.data[0] = nondet_u8();
    orig.data[payload_len - 1U] = nondet_u8();
  }

  uint8_t wire[72];
  memcpy(wire, (const uint8_t *)&orig, pckt_len);

  uint32_t split = nondet_u32();
  __CPROVER_assume(split >= 1U && split < pckt_len);

  /* First chunk: partial packet stored in can_write_buffer */
  comms_can_write(wire, split);
  __CPROVER_assert(cbmc_sent_count == 0U, "partial packet not sent prematurely");
  __CPROVER_assert(can_write_buffer.ptr == split, "buffer ptr matches split");
  __CPROVER_assert(can_write_buffer.tail_size == pckt_len - split, "tail_size matches remainder");

  /* Second chunk: completes packet and dispatches via can_send */
  comms_can_write(&wire[split], pckt_len - split);
  __CPROVER_assert(cbmc_sent_count == 1U, "completed packet dispatched once");
  __CPROVER_assert(can_write_buffer.ptr == 0U && can_write_buffer.tail_size == 0U,
                   "overflow buffer reset after dispatch");
  __CPROVER_assert(cbmc_last_sent.addr == orig.addr, "addr preserved");
  __CPROVER_assert(cbmc_last_sent.data_len_code == orig.data_len_code, "dlc preserved");
  __CPROVER_assert(cbmc_last_sent_bus == orig.bus, "bus preserved");
  if (payload_len > 0U) {
    __CPROVER_assert(cbmc_last_sent.data[0] == orig.data[0], "first payload byte preserved");
    __CPROVER_assert(cbmc_last_sent.data[payload_len - 1U] == orig.data[payload_len - 1U],
                     "last payload byte preserved");
  }
}

/* 2. Standard 64-byte chunked read of a 70-byte CAN-FD frame (no overlap) */
void proof_comms_can_read_chunking(void) {
  comms_can_reset();
  can_rx_q.w_ptr = 0U;
  can_rx_q.r_ptr = 0U;

  CANPacket_t orig = {0};
  uint8_t dlc = nondet_u8();
  __CPROVER_assume(dlc <= 15U);
  orig.data_len_code = dlc;
  orig.addr = nondet_u32() & 0x7FFU;
  orig.data[0] = nondet_u8();
  orig.data[63] = nondet_u8();

  uint32_t pckt_len = CANPACKET_HEAD_SIZE + dlc_to_len[dlc];
  __CPROVER_assert(can_push(&can_rx_q, &orig), "enqueue packet");

  uint8_t chunk1[64];
  uint8_t chunk2[64];
  int n1 = comms_can_read(chunk1, 64U);
  __CPROVER_assert(n1 >= 0 && (uint32_t)n1 <= 64U, "first read bounded by max_len");

  int n2 = comms_can_read(chunk2, 64U);
  __CPROVER_assert(n2 >= 0 && (uint32_t)n2 <= 64U, "second read bounded by max_len");
  __CPROVER_assert((uint32_t)n1 + (uint32_t)n2 == pckt_len, "total bytes equal packet size");
  __CPROVER_assert(can_read_buffer.ptr == 0U, "read overflow buffer drained");

  /* Reassembled bytes match original packet */
  uint8_t out[72];
  memcpy(out, chunk1, (uint32_t)n1);
  if (n2 > 0) {
    memcpy(&out[n1], chunk2, (uint32_t)n2);
  }
  CANPacket_t decoded = {0};
  memcpy(&decoded, out, pckt_len);
  __CPROVER_assert(decoded.addr == orig.addr, "decoded addr matches");
  __CPROVER_assert(decoded.data_len_code == orig.data_len_code, "decoded dlc matches");
  if (dlc_to_len[dlc] > 0U) {
    __CPROVER_assert(decoded.data[0] == orig.data[0], "decoded first byte matches");
  }
  if (dlc_to_len[dlc] == 64U) {
    __CPROVER_assert(decoded.data[63] == orig.data[63], "decoded last CAN-FD byte matches");
  }
}

/*
 * BUG WITNESS: board/can_comms.h:56 calls memcpy() on overlapping source and
 * destination inside can_read_buffer.data whenever a partial packet tail takes
 * more than two reads to drain (2 * overflow_len < can_read_buffer.ptr).
 * Example: a 70-byte CAN-FD frame read with max_len = 20 leaves 50 bytes in
 * can_read_buffer.data; the second read shifts 30 bytes left by 20 bytes,
 * overlapping bytes [20..30). Under C11 / standard memcpy this is UB (should
 * be memmove). Note: Panda's STM32 firmware compiles with -fno-builtin and its
 * own forward-copy board/libc.h memcpy, which masks this on hardware today.
 */
void bug_witness_can_read_overlapping_memcpy(void) {
  comms_can_reset();
  can_rx_q.w_ptr = 0U;
  can_rx_q.r_ptr = 0U;

  CANPacket_t orig = {0};
  orig.data_len_code = 15U; /* 64-byte CAN-FD payload -> 70-byte packet */
  __CPROVER_assert(can_push(&can_rx_q, &orig), "enqueue");

  uint8_t chunk[20];
  (void)comms_can_read(chunk, 20U); /* puts 50 bytes into can_read_buffer */
  (void)comms_can_read(chunk, 20U); /* memcpy(data, data+20, 30) -> OVERLAP UB */
}
