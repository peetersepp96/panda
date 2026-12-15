/*
 * CBMC formal verification proofs for Panda soft-flasher / bootstub
 * comms_control_handler() and comms_endpoint2_write() (board/flasher.h).
 */
#include "cbmc_panda_stubs.h"

typedef struct {
  uint8_t request_type;
  uint8_t request;
  uint16_t param1;
  uint16_t param2;
  uint16_t length;
} __attribute__((packed)) ControlPacket_t;

/* Model a small 256-byte app flash region so CBMC verifies real memory bounds */
#define CBMC_FLASH_WORDS 64U
static uint32_t cbmc_flash_mem[CBMC_FLASH_WORDS];

/* Minimal hardware stubs matching board/stm32h7/llflash.h semantics */
static bool cbmc_hw_flash_locked = true;
static uint32_t cbmc_erased_sectors = 0U;
static uint32_t cbmc_reset_count = 0U;
static uint32_t enter_bootloader_mode = 0U;
static uint8_t hw_type = 5U;

#define LED_RED 0U
#define LED_GREEN 1U
static void led_set(uint8_t led, bool on) { (void)led; (void)on; }

static bool flash_is_locked(void) { return cbmc_hw_flash_locked; }
static void flash_unlock(void) { cbmc_hw_flash_locked = false; }

/* Exact logic from board/stm32h7/llflash.h:13-22 */
static bool flash_erase_sector(uint8_t sector, bool is_unlocked) {
  if (sector != 0U && sector < 8U && is_unlocked) {
    cbmc_erased_sectors |= (1U << sector);
    return true;
  }
  return false;
}

/* Exact dereference semantics from board/stm32h7/llflash.h:24-29 */
static void flash_write_word(void *ptr, uint32_t data) {
  uint32_t *pp = (uint32_t *)ptr;
  *pp = data;
}

static void flush_write_buffer(void) {}
static void NVIC_SystemReset(void) { cbmc_reset_count++; }
static void flasher_peripherals_init(void) {}
static void gpio_usb_init(void) {}
static void led_init(void) {}
static void usb_init(void) {}
static void gpio_spi_init(void) {}
static void spi_init(void) {}
static void enable_interrupts(void) {}
static void hexdump(const uint8_t *d, int l) { (void)d; (void)l; }

typedef struct { bool has_spi; } flasher_board_t;
static flasher_board_t flasher_board = { .has_spi = true };
static flasher_board_t *current_board = &flasher_board;

#include "board/flasher.h"

/* Override APP_START_ADDRESS inside flasher.h test only via helper after include */
uint8_t nondet_u8(void);
uint16_t nondet_u16(void);

/*
 * 1. Flasher control handler: bounded response length, bootloader sector 0
 * never erased, erase rejected while locked.
 */
void proof_flasher_control_bounds(void) {
  prog_ptr = NULL;
  unlocked = false;
  cbmc_hw_flash_locked = true;
  cbmc_erased_sectors = 0U;

  ControlPacket_t req;
  req.request_type = nondet_u8();
  req.request = nondet_u8();
  req.param1 = nondet_u16();
  req.param2 = nondet_u16();
  req.length = nondet_u16();

  uint8_t resp[USBPACKET_MAX_SIZE];
  memset(resp, 0, sizeof(resp));

  int rlen = comms_control_handler(&req, resp);
  __CPROVER_assert(rlen >= 0 && (uint32_t)rlen <= USBPACKET_MAX_SIZE,
                   "flasher resp_len bounded by USBPACKET_MAX_SIZE");

  /* Sector 0 (bootstub) can NEVER be erased */
  __CPROVER_assert((cbmc_erased_sectors & 1U) == 0U, "sector 0 never erased");

  /* While locked, 0xb2 must NOT erase any sector */
  if (req.request == 0xb2U) {
    __CPROVER_assert(cbmc_erased_sectors == 0U, "locked flasher rejects 0xb2 erase");
  }
}

/*
 * BUG WITNESS 1: board/flasher.h:111-118 (`comms_endpoint2_write`) does NOT
 * check `unlocked` or `prog_ptr != NULL`. Before `0xb1` (unlock), `prog_ptr`
 * is NULL (line 8); sending 4+ bytes to endpoint 2 dereferences NULL inside
 * `flash_write_word(prog_ptr, ...)`.
 */
void bug_witness_flasher_ep2_null_prog_ptr(void) {
  prog_ptr = NULL;
  unlocked = false;
  uint8_t payload[4] = { 0x11, 0x22, 0x33, 0x44 };
  comms_endpoint2_write(payload, sizeof(payload));
}

/*
 * BUG WITNESS 2: board/flasher.h:111-118 increments `prog_ptr++` on every
 * 4-byte word with NO upper-bound check against the end of STM32H7 flash.
 * Writing more bytes than the app flash region overflows past the end of flash.
 */
void bug_witness_flasher_ep2_no_upper_bound(void) {
  unlocked = true;
  /* Start near the end of our modeled app flash buffer */
  prog_ptr = &cbmc_flash_mem[CBMC_FLASH_WORDS - 1U];
  uint8_t payload[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
  /* Second word writes past end of cbmc_flash_mem -> OOB dereference */
  comms_endpoint2_write(payload, sizeof(payload));
}
