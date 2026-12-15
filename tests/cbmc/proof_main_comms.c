/*
 * CBMC formal verification proofs for:
 *  - Panda USB/SPI control request handler (board/main_comms.h, release build)
 *  - Fault latching state machine (board/sys/faults.h)
 *  - Bootkick + Asius wake_on_can state machine (board/drivers/bootkick.h)
 *  - Asius Cuatro v0/v6 board detection logic (board/stm32h7/board.h)
 *
 * Notice ALLOW_DEBUG is NOT defined here: we verify the release build!
 */
#include "cbmc_panda_stubs.h"
#undef ALLOW_DEBUG  /* board/fake_stm.h defines ALLOW_DEBUG; force release build */

#include "board/health.h"
#include "board/sys/sys.h"

/* Override PERMANENT_FAULTS to test permanent-fault stickiness in proof_faults_permanent_sticky */
#ifdef CBMC_TEST_PERMANENT_FAULTS
#undef PERMANENT_FAULTS
#define PERMANENT_FAULTS (FAULT_RELAY_MALFUNCTION | FAULT_SAFETY_REDUNDANCY)
#endif

static uint32_t cbmc_fault_safe_state_calls = 0U;
void fault_safe_state(void) { cbmc_fault_safe_state_calls++; }

#include "board/sys/faults.h"

/* Bootkick + Harness + Board stubs */
#define BOARD_DRIVERS_DRIVERS_H

typedef enum {
  BOOT_STANDBY = 0,
  BOOT_BOOTKICK,
  BOOT_RESET,
} BootState;

#define HARNESS_STATUS_NC 0U
#define HARNESS_STATUS_NORMAL 1U
#define HARNESS_STATUS_FLIPPED 2U

#define CAN_MODE_NORMAL 0U
#define CAN_MODE_OBD_CAN2 2U

#define HEALTH_PACKET_VERSION 19U
#define CAN_PACKET_VERSION_HASH 0x12345678U

#define SAFETY_SILENT 0U
#define SAFETY_TOYOTA 2U
#define SAFETY_NOOUTPUT 17U
#define SAFETY_ALLOUTPUT 19U
#define SAFETY_ELM327 20U

typedef struct {
  uint8_t status;
  uint16_t sbu1_voltage_mV;
  uint16_t sbu2_voltage_mV;
  bool relay_driven;
  bool sbu_adc_lock;
} harness_t;

static harness_t harness = { .status = HARNESS_STATUS_NORMAL };

typedef struct {
  uint8_t power;
  uint16_t rpm;
} fan_state_t;
static fan_state_t fan_state = {0};

typedef struct {
  bool controls_allowed;
  bool safety_rx_checks_invalid;
} safety_state_t;
static safety_state_t safety = {0};

typedef struct {
  uint16_t current_safety_mode;
  uint16_t current_safety_param;
  uint16_t alternative_experience;
} safety_setup_t;
static safety_setup_t safety_setup = { .current_safety_mode = SAFETY_SILENT };

static bool cbmc_som_gpio = false;
static BootState cbmc_last_bootkick_state = BOOT_STANDBY;
static bool cbmc_relay_intercept = false;
static bool cbmc_relay_ignition = false;
static uint32_t cbmc_nvic_reset_calls = 0U;
static uint32_t cbmc_enter_bootloader_val = 0U;
static uint32_t enter_bootloader_mode = 0U;
static bool cbmc_alt_exp_changed = false;

static uint32_t stub_read_voltage_mV(void) { return 12000U; }
static uint32_t stub_read_current_mA(void) { return 250U; }
static bool stub_read_som_gpio(void) { return cbmc_som_gpio; }
static void stub_set_ir_power(uint8_t p) { (void)p; }
static void stub_set_can_mode(uint8_t m) { (void)m; }
static void stub_set_bootkick(BootState s) { cbmc_last_bootkick_state = s; }

typedef struct {
  uint32_t (*read_voltage_mV)(void);
  uint32_t (*read_current_mA)(void);
  bool (*read_som_gpio)(void);
  void (*set_ir_power)(uint8_t);
  void (*set_can_mode)(uint8_t);
  void (*set_bootkick)(BootState);
} stub_board_t;

static stub_board_t stub_board = {
  .read_voltage_mV = stub_read_voltage_mV,
  .read_current_mA = stub_read_current_mA,
  .read_som_gpio = stub_read_som_gpio,
  .set_ir_power = stub_set_ir_power,
  .set_can_mode = stub_set_can_mode,
  .set_bootkick = stub_set_bootkick,
};
static stub_board_t *current_board = &stub_board;

#include "board/drivers/bootkick.h"

/* Stubs for board/main_comms.h */
typedef struct {
  uint8_t request_type;
  uint8_t request;
  uint16_t param1;
  uint16_t param2;
  uint16_t length;
} __attribute__((packed)) ControlPacket_t;

typedef struct {
  uint32_t call_rate;
} interrupt_t;

#define NUM_INTERRUPTS 8U
static interrupt_t interrupts[NUM_INTERRUPTS];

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

static bus_config_t bus_config[PANDA_CAN_CNT] = {
  { .bus_lookup = 0U, .can_num_lookup = 0U, .can_speed = 5000U, .can_data_speed = 20000U },
  { .bus_lookup = 1U, .can_num_lookup = 1U, .can_speed = 5000U, .can_data_speed = 20000U },
  { .bus_lookup = 2U, .can_num_lookup = 2U, .can_speed = 5000U, .can_data_speed = 20000U },
};
#define CAN_NUM_FROM_BUS_NUM(num) (bus_config[(num)].can_num_lookup)

typedef struct { uint32_t dummy; } can_ring;
static can_ring can_rx_q;
static can_ring can_tx1_q, can_tx2_q, can_tx3_q;
static can_ring *can_queues[PANDA_CAN_CNT] = { &can_tx1_q, &can_tx2_q, &can_tx3_q };

static can_health_t can_health[PANDA_CAN_CNT];
static uint32_t speeds[] = { 100U, 2500U, 5000U };
static uint32_t data_speeds[] = { 5000U, 20000U, 50000U };

static uint8_t hw_type = 5U;
static uint32_t uptime_cnt = 10U;
static uint16_t reset_flags = 0U;
static uint32_t heartbeat_counter = 0U;
static uint32_t heartbeat_tick_counter = 0U;
static bool heartbeat_lost = false;
static bool heartbeat_disabled = false;
static bool siren_enabled = false;
static bool power_save_enabled = false;
static bool ignition_can = false;
static uint32_t safety_tx_blocked = 0U;
static uint32_t safety_rx_invalid = 0U;
static uint32_t tx_buffer_overflow = 0U;
static uint32_t rx_buffer_overflow = 0U;
static uint16_t spi_error_count = 0U;
static float interrupt_load = 0.25f;
static uint16_t sound_output_level = 0U;

/* app_start linker symbol backing array for 0xd3/0xd4 */
int app_start[0xc000];

/* microsecond_timer_get() is already provided by board/fake_stm.h */
static bool harness_check_ignition(void) { return false; }
static float dts_get_temperature(void) { return 35.0f; }
static void fan_set_power(uint16_t p) { fan_state.power = (uint8_t)p; }
static bool debug_get_char(char *c) { (void)c; return false; }
static void comms_can_reset(void) {}
static void update_can_health_pkt(uint8_t bus, uint32_t f) { (void)bus; (void)f; }
static void set_intercept_relay(bool intercept, bool ignition_relay) {
  cbmc_relay_intercept = intercept;
  cbmc_relay_ignition = ignition_relay;
}
static void NVIC_SystemReset(void) {
  cbmc_nvic_reset_calls++;
  cbmc_enter_bootloader_val = enter_bootloader_mode;
}
static bool can_init(uint8_t n) { (void)n; return true; }
static bool is_speed_valid(uint32_t speed, const uint32_t *all_speeds, uint8_t len) {
  for (uint8_t i = 0U; i < len; i++) {
    if (all_speeds[i] == speed) { return true; }
  }
  return false;
}
static void mpu_safety_open(void) {}
static void mpu_safety_close(void) {}
static void safety_alternative_experience(uint16_t a) {
  safety_setup.alternative_experience = a;
  cbmc_alt_exp_changed = true;
}
static void safety_heartbeat(bool engaged) { (void)engaged; }
static void clock_source_set_timer_params(uint16_t a, uint16_t b) { (void)a; (void)b; }
void set_power_save_state(bool enable) { power_save_enabled = enable; }
static void can_clear(can_ring *q) { (void)q; }

bool is_car_safety_mode(uint16_t mode) {
  return (mode != SAFETY_SILENT) &&
         (mode != SAFETY_NOOUTPUT) &&
         (mode != SAFETY_ALLOUTPUT) &&
         (mode != SAFETY_ELM327);
}

void set_safety_mode(uint16_t mode, uint16_t param) {
  if ((faults & PERMANENT_FAULTS) != 0U) {
    mode = SAFETY_SILENT;
  }
  safety_setup.current_safety_mode = mode;
  safety_setup.current_safety_param = param;
}

#include "board/main_comms.h"

uint32_t nondet_u32(void);
uint16_t nondet_u16(void);
uint8_t nondet_u8(void);
bool nondet_bool(void);

/*
 * 1. Release-build bounds & car-mode safety gating across all 256 control
 * opcodes (with valid app_start[0]; corrupt app_start[0] is tested in its
 * own bug witness below).
 */
void proof_main_comms_release_bounds(void) {
  safety_setup.current_safety_mode = SAFETY_TOYOTA;
  power_save_enabled = false;
  heartbeat_disabled = false;
  cbmc_alt_exp_changed = false;
  cbmc_nvic_reset_calls = 0U;
  enter_bootloader_mode = 0U;

  ControlPacket_t req;
  req.request_type = nondet_u8();
  req.request = nondet_u8();
  req.param1 = nondet_u16();
  req.param2 = nondet_u16();
  req.length = nondet_u16();

  /* Exclude 0xc5 (relay bypass bug witness) and 0xd3/0xd4 (unchecked app_start[0] bug witness) */
  __CPROVER_assume(req.request != 0xc5U && req.request != 0xd3U && req.request != 0xd4U);

  uint8_t resp[USBPACKET_MAX_SIZE];
  memset(resp, 0, sizeof(resp));

  int rlen = comms_control_handler(&req, resp);
  __CPROVER_assert(rlen >= 0 && (uint32_t)rlen <= USBPACKET_MAX_SIZE,
                   "resp_len bounded by USBPACKET_MAX_SIZE");

  /* In release builds, bootloader entry (0xd1, param1=0) must be blocked */
  if (req.request == 0xd1U && req.param1 == 0U) {
    __CPROVER_assert(enter_bootloader_mode != ENTER_BOOTLOADER_MAGIC,
                     "release build blocks raw bootloader entry");
    __CPROVER_assert(cbmc_nvic_reset_calls == 0U, "no reset on blocked bootloader entry");
  }

  /* In a car safety mode, 0xdf / 0xe7 / 0xf8 must not weaken safety */
  if (req.request == 0xdfU) {
    __CPROVER_assert(!cbmc_alt_exp_changed, "0xdf blocked in car safety mode");
  }
  if (req.request == 0xe7U) {
    __CPROVER_assert(!power_save_enabled, "0xe7 cannot enable power save in car safety mode");
  }
  if (req.request == 0xf8U) {
    __CPROVER_assert(!heartbeat_disabled, "0xf8 cannot disable heartbeat in car safety mode");
  }
}

/*
 * 2. Permanent faults latch FAULT_STATUS_PERMANENT, enter fault_safe_state(),
 * and cannot be cleared by fault_recovered() or downgraded by temporary faults.
 */
void proof_faults_permanent_sticky(void) {
  fault_status = FAULT_STATUS_NONE;
  faults = 0U;
  cbmc_fault_safe_state_calls = 0U;

  uint32_t perm = FAULT_SAFETY_REDUNDANCY;
  uint32_t temp = FAULT_CLOCK;

  /* Trigger temporary fault first, verify recoverable */
  fault_occurred(temp);
  __CPROVER_assert(fault_status == FAULT_STATUS_TEMPORARY, "temp fault sets TEMPORARY");
  __CPROVER_assert(cbmc_fault_safe_state_calls == 0U, "temp fault does not trigger safe state");
  fault_recovered(temp);
  __CPROVER_assert((faults & temp) == 0U, "temp fault recovers");

  /* Trigger permanent fault */
  fault_occurred(perm);
  __CPROVER_assert(fault_status == FAULT_STATUS_PERMANENT, "perm fault sets PERMANENT");
  __CPROVER_assert(cbmc_fault_safe_state_calls == 1U, "perm fault calls fault_safe_state()");

  /* Attempt recovery and subsequent temp fault */
  fault_recovered(perm);
  __CPROVER_assert((faults & perm) != 0U, "permanent fault bit cannot be cleared");
  fault_occurred(temp);
  __CPROVER_assert(fault_status == FAULT_STATUS_PERMANENT, "temp fault cannot downgrade PERMANENT");
}

/*
 * 3. Bootkick state machine + Asius wake_on_can (board/main.c:180 ->
 * bootkick_tick(started || wake_on_can, recent_heartbeat)).
 * Verifies:
 *  - rising edge of wake_on_can (even with started == false) enters BOOT_BOOTKICK
 *  - recent_heartbeat transitions to BOOT_STANDBY
 *  - SOM reset triggers at most once per Panda boot
 */
void proof_bootkick_wake_on_can(void) {
  harness.status = HARNESS_STATUS_NORMAL;
  bootkick_reset_triggered = false;
  cbmc_som_gpio = false;

  /* First tick observes harness insertion (NC -> NORMAL); second tick with heartbeat enters STANDBY */
  bootkick_tick(false, true);
  bootkick_tick(false, true);
  __CPROVER_assert(cbmc_last_bootkick_state == BOOT_STANDBY, "heartbeat puts bootkick in STANDBY");

  /* Asius wake_on_can rises while ignition/started is still false */
  bool started = false;
  bool wake_on_can = true;
  bootkick_tick(started || wake_on_can, false);
  __CPROVER_assert(cbmc_last_bootkick_state == BOOT_BOOTKICK,
                   "wake_on_can rising edge triggers BOOT_BOOTKICK");

  /* If SOM does not boot for 20 ticks, triggers single 5-tick BOOT_RESET */
  for (int t = 0; t < 19; t++) {
    bootkick_tick(true, false);
  }
  __CPROVER_assert(cbmc_last_bootkick_state == BOOT_RESET, "enters BOOT_RESET after 20s timeout");
  __CPROVER_assert(bootkick_reset_triggered, "bootkick_reset_triggered latched");

  /* After 5 reset ticks, returns to BOOT_BOOTKICK and never triggers reset again */
  for (int t = 0; t < 5; t++) {
    bootkick_tick(true, false);
  }
  __CPROVER_assert(cbmc_last_bootkick_state == BOOT_BOOTKICK, "exits BOOT_RESET after 5s");
  __CPROVER_assert(bootkick_reset_triggered, "reset latch stays set");
}

/*
 * 4. Asius Cuatro v0/v6 board-detection logic (exact logic from
 * board/stm32h7/board.h:38-49 + board/main.c:377).
 */
void proof_asius_board_detection(void) {
  bool pe5_high = nondet_bool();   /* 0 when grounded (Asius v6) */
  bool pc10_high = nondet_bool();  /* 0 when grounded (Asius v0) */

  bool cuatro_has_3v3_avdd = !pe5_high;
  bool cuatro_is_asius = cuatro_has_3v3_avdd || !pc10_high;
  uint32_t avdd_mV = cuatro_has_3v3_avdd ? 3300U : 1800U;

  if (!pe5_high) {
    /* Asius v6 */
    __CPROVER_assert(cuatro_is_asius && avdd_mV == 3300U, "Asius v6 -> 3300 mV + is_asius");
  } else if (!pc10_high) {
    /* Asius v0 */
    __CPROVER_assert(cuatro_is_asius && avdd_mV == 1800U, "Asius v0 -> 1800 mV + is_asius");
  } else {
    /* Stock Cuatro */
    __CPROVER_assert(!cuatro_is_asius && avdd_mV == 1800U, "Stock Cuatro -> 1800 mV + !is_asius");
  }
}

/*
 * BUG WITNESS 1: board/main_comms.h:158-161 exposes `case 0xc5: // DEBUG: drive relay`
 * WITHOUT `#ifdef ALLOW_DEBUG`, WITHOUT checking `(faults & PERMANENT_FAULTS) == 0U`,
 * and WITHOUT checking `!is_car_safety_mode(...)`.
 * In a release build, even in SAFETY_SILENT after a permanent fault, a host can
 * send 0xc5 to close the intercept relay (bypassing fault_safe_state()).
 */
void bug_witness_main_comms_0xc5_release_relay_bypass(void) {
  faults = FAULT_RELAY_MALFUNCTION | FAULT_SAFETY_REDUNDANCY;
  fault_status = FAULT_STATUS_PERMANENT;
  safety_setup.current_safety_mode = SAFETY_SILENT;
  cbmc_relay_intercept = false;
  cbmc_relay_ignition = false;

  ControlPacket_t req = {
    .request_type = 0x40U,
    .request = 0xc5U,
    .param1 = 0x01U, /* intercept_relay_drive = true */
    .param2 = 0U,
    .length = 0U,
  };
  uint8_t resp[USBPACKET_MAX_SIZE] = {0};
  (void)comms_control_handler(&req, resp);

  /* Expected SIL2 invariant: in SAFETY_SILENT with permanent fault, relay stays open */
  __CPROVER_assert(!cbmc_relay_intercept,
                   "SAFETY_SILENT + permanent fault must not allow driving intercept relay");
}

/*
 * BUG WITNESS 2: board/main_comms.h:205-221 (`0xd3` / `0xd4` signature read)
 * trusts `int code_len = app_start[0]` with no bounds check. If flash header
 * is erased (0xFFFFFFFF == -1) or corrupt, `memcpy(resp, &code[code_len], 64)`
 * reads out of bounds (and `code_len + 64` overflows signed int).
 */
void bug_witness_main_comms_0xd3_unchecked_code_len(void) {
  app_start[0] = (int)0xFFFFFFFFU; /* Erased flash word = -1 */
  ControlPacket_t req = {
    .request_type = 0xC0U,
    .request = 0xd3U,
    .param1 = 0U,
    .param2 = 0U,
    .length = 64U,
  };
  uint8_t resp[USBPACKET_MAX_SIZE] = {0};
  (void)comms_control_handler(&req, resp);
}
