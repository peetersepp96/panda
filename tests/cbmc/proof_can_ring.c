/*
 * CBMC formal verification proofs for Panda CAN ring buffers, checksums,
 * orientation mapping, and safety-gated can_send() (board/drivers/can_common.h).
 */
#include "cbmc_panda_stubs.h"

/* Forward declarations & stubs needed by board/drivers/can_common.h */
static bool cbmc_safety_tx_allow = false;
static uint32_t cbmc_safety_tx_calls = 0U;
static uint32_t cbmc_process_can_calls = 0U;
static uint8_t cbmc_last_process_can_bus = 0xFFU;
static bool cbmc_mpu_open = false;

bool can_init(uint8_t can_number) { (void)can_number; return true; }
void process_can(uint8_t can_number) {
  cbmc_process_can_calls++;
  cbmc_last_process_can_bus = can_number;
}
void can_tx_comms_resume_usb(void) {}
void can_tx_comms_resume_spi(void) {}
void refresh_can_tx_slots_available(void) {}
void fault_safe_state(void) {}
void mpu_safety_open(void) { cbmc_mpu_open = true; }
void mpu_safety_close(void) { cbmc_mpu_open = false; }

bool safety_tx_hook(CANPacket_t *to_send) {
  __CPROVER_assert(cbmc_mpu_open, "safety_tx_hook must run with MPU safety window open");
  (void)to_send;
  cbmc_safety_tx_calls++;
  return cbmc_safety_tx_allow;
}

/* Stubs for ignition.h globals */
#define BOARD_DRIVERS_DRIVERS_H
#define OPENDBC_SAFETY_IGNITION_H
#include "board/health.h"
#include "board/main_declarations.h"
#include "board/boards/board_declarations.h"

/* Minimal can_ring & bus_config_t declarations matching board/drivers/drivers.h */
typedef struct {
  volatile uint32_t w_ptr;
  volatile uint32_t r_ptr;
  uint32_t fifo_size;
  CANPacket_t *elems;
} can_ring;

typedef struct {
  uint8_t bus_lookup;
  uint8_t can_num_lookup;
  uint32_t can_speed;
  uint32_t can_data_speed;
  bool canfd_auto;
  bool canfd_enabled;
  bool brs_enabled;
  bool canfd_non_iso;
} bus_config_t;

#define CAN_NUM_FROM_BUS_NUM(num) (bus_config[(num)].can_num_lookup)

#include "board/drivers/can_common.h"

uint32_t nondet_u32(void);
uint8_t nondet_u8(void);
bool nondet_bool(void);

/* 1. Ring buffer FIFO invariants, wrap-around, and full/empty safety */
void proof_can_ring_push_pop_fifo(void) {
  CANPacket_t backing[4];
  can_ring q = {
    .w_ptr = nondet_u32(),
    .r_ptr = nondet_u32(),
    .fifo_size = 4U,
    .elems = backing,
  };
  __CPROVER_assume(q.w_ptr < q.fifo_size);
  __CPROVER_assume(q.r_ptr < q.fifo_size);

  uint32_t empty0 = can_slots_empty(&q);
  __CPROVER_assert(empty0 <= q.fifo_size - 1U, "empty slots bounded by fifo_size - 1");

  CANPacket_t p1 = {0};
  p1.addr = nondet_u32() & 0x7FFU;
  p1.data_len_code = 8U;
  p1.data[0] = nondet_u8();

  bool pushed = can_push(&q, &p1);
  __CPROVER_assert(q.w_ptr < q.fifo_size && q.r_ptr < q.fifo_size, "ptrs in bounds after push");

  if (empty0 == 0U) {
    __CPROVER_assert(!pushed, "push must fail when queue is full");
    __CPROVER_assert(can_slots_empty(&q) == 0U, "still full after rejected push");
  } else {
    __CPROVER_assert(pushed, "push must succeed when queue has empty slot");
    __CPROVER_assert(can_slots_empty(&q) == empty0 - 1U, "empty slots decrease by 1");
  }

  /* Verify exact FIFO roundtrip from an empty queue across wrap-around */
  can_clear(&q);
  __CPROVER_assert(can_slots_empty(&q) == q.fifo_size - 1U, "clear restores full capacity");
  /* Shift r_ptr and w_ptr to near-end to exercise wrap-around */
  uint32_t start = nondet_u32();
  __CPROVER_assume(start < q.fifo_size);
  q.r_ptr = start;
  q.w_ptr = start;

  CANPacket_t a = {0}, b = {0}, c = {0}, d = {0};
  a.addr = 0x101U; a.data[0] = nondet_u8();
  b.addr = 0x202U; b.data[0] = nondet_u8();
  c.addr = 0x303U; c.data[0] = nondet_u8();
  d.addr = 0x404U;

  __CPROVER_assert(can_push(&q, &a), "push 1");
  __CPROVER_assert(can_push(&q, &b), "push 2");
  __CPROVER_assert(can_push(&q, &c), "push 3 (fills 3/4 capacity)");
  __CPROVER_assert(!can_push(&q, &d), "push 4 must fail when full");

  CANPacket_t out = {0};
  __CPROVER_assert(can_pop(&q, &out) && out.addr == 0x101U && out.data[0] == a.data[0], "pop 1 FIFO");
  __CPROVER_assert(can_pop(&q, &out) && out.addr == 0x202U && out.data[0] == b.data[0], "pop 2 FIFO");
  __CPROVER_assert(can_pop(&q, &out) && out.addr == 0x303U && out.data[0] == c.data[0], "pop 3 FIFO");
  __CPROVER_assert(!can_pop(&q, &out), "pop 4 fails on empty");
  __CPROVER_assert(can_slots_empty(&q) == 3U, "empty again");
}

/* 2. CAN packet XOR checksum roundtrip & single-bit flip detection */
void proof_can_checksum_roundtrip(void) {
  CANPacket_t pkt = {0};
  uint8_t dlc = nondet_u8();
  __CPROVER_assume(dlc <= 15U);
  pkt.data_len_code = dlc;
  pkt.bus = nondet_u8() & 0x7U;
  pkt.fd = nondet_u8() & 0x1U;
  pkt.addr = nondet_u32() & 0x1FFFFFFFU;
  pkt.extended = nondet_u8() & 0x1U;
  pkt.returned = nondet_u8() & 0x1U;
  pkt.rejected = nondet_u8() & 0x1U;

  uint32_t len = GET_LEN(&pkt);
  __CPROVER_assert(len <= 64U, "GET_LEN bounded by 64");
  /* Fill a symbolic byte inside payload */
  uint32_t idx = nondet_u32();
  if (len > 0U) {
    __CPROVER_assume(idx < len);
    pkt.data[idx] = nondet_u8();
  }

  can_set_checksum(&pkt);
  __CPROVER_assert(can_check_checksum(&pkt), "checksum valid immediately after can_set_checksum");

  /* Flipping any non-zero bitmask that preserves data_len_code invalidates the XOR checksum */
  uint32_t total = CANPACKET_HEAD_SIZE + len;
  uint32_t flip_pos = nondet_u32();
  uint8_t flip_mask = nondet_u8();
  __CPROVER_assume(flip_pos < total);
  __CPROVER_assume(flip_mask != 0U);
  if (flip_pos == 0U) {
    /* Preserve upper nibble (data_len_code) so packet length does not change */
    __CPROVER_assume((flip_mask & 0xF0U) == 0U);
  }
  ((uint8_t *)&pkt)[flip_pos] ^= flip_mask;
  __CPROVER_assert(!can_check_checksum(&pkt), "bit flip invalidates checksum");
}

/* 3. can_send safety gate: rejected frames NEVER enter TX queues, always logged to RX */
void proof_can_send_safety_gate(void) {
  can_clear(&can_rx_q);
  can_clear(&can_tx1_q);
  can_clear(&can_tx2_q);
  can_clear(&can_tx3_q);
  safety_tx_blocked = 0U;
  tx_buffer_overflow = 0U;
  rx_buffer_overflow = 0U;
  cbmc_safety_tx_calls = 0U;
  cbmc_process_can_calls = 0U;

  CANPacket_t pkt = {0};
  pkt.addr = nondet_u32() & 0x7FFU;
  pkt.data_len_code = nondet_u8() & 0xFU;
  uint8_t bus = nondet_u8();
  bool allow = nondet_bool();
  cbmc_safety_tx_allow = allow;

  can_send(&pkt, bus, false);

  __CPROVER_assert(cbmc_safety_tx_calls == 1U, "safety_tx_hook called exactly once");
  __CPROVER_assert(!cbmc_mpu_open, "MPU safety window closed after can_send");

  if (!allow) {
    /* Must NOT enqueue on any TX bus */
    __CPROVER_assert(can_tx1_q.w_ptr == 0U && can_tx2_q.w_ptr == 0U && can_tx3_q.w_ptr == 0U,
                     "rejected packet never queued for TX");
    __CPROVER_assert(cbmc_process_can_calls == 0U, "process_can not called on reject");
    __CPROVER_assert(safety_tx_blocked == 1U, "safety_tx_blocked incremented");

    CANPacket_t rx = {0};
    __CPROVER_assert(can_pop(&can_rx_q, &rx), "rejected packet pushed to rx_q");
    __CPROVER_assert(rx.rejected == 1U && rx.returned == 0U, "rejected flag set");
    __CPROVER_assert(can_check_checksum(&rx), "rejected receipt has valid checksum");
  } else {
    __CPROVER_assert(safety_tx_blocked == 0U, "allowed packet not counted as blocked");
    if (bus < PANDA_CAN_CNT) {
      __CPROVER_assert(can_queues[bus]->w_ptr == 1U, "allowed packet queued on target bus");
      __CPROVER_assert(cbmc_process_can_calls == 1U, "process_can invoked");
    } else {
      /* Invalid bus number must be silently dropped without OOB access */
      __CPROVER_assert(can_tx1_q.w_ptr == 0U && can_tx2_q.w_ptr == 0U && can_tx3_q.w_ptr == 0U,
                       "out-of-range bus does not queue");
    }
  }
}

/* 4. Harness orientation mapping stays in bounds and is an exact involution */
void proof_can_orientation_bijection(void) {
  bool flipped = nondet_bool();
  can_set_orientation(flipped);
  for (uint8_t i = 0U; i < PANDA_CAN_CNT; i++) {
    uint8_t b = bus_config[i].bus_lookup;
    uint8_t c = bus_config[i].can_num_lookup;
    __CPROVER_assert(b < PANDA_CAN_CNT && c < PANDA_CAN_CNT, "lookup indices in range");
    __CPROVER_assert(bus_config[b].can_num_lookup == i, "bus_lookup and can_num_lookup are inverses");
  }
}
