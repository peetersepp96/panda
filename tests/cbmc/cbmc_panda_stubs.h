#ifndef CBMC_PANDA_STUBS_H
#define CBMC_PANDA_STUBS_H

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

_Static_assert(sizeof(int) == 4 && sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8,
               "CBMC harness assumes LP64/ILP32 with 32-bit int and 64-bit uint64_t");

/* Standard memory helpers (let CBMC check bounds and C11 overlap rules unless
 * a harness explicitly includes board/libc.h). */
#include <string.h>
#ifndef CBMC_USE_BOARD_LIBC
#define BOARD_LIBC_H
static inline void assert_fatal(bool condition, const char *msg) {
  (void)msg;
  __CPROVER_assert(condition, "assert_fatal condition must hold");
}
static inline void delay(uint32_t a) { (void)a; }
#endif

#include "board/config.h"
#include "board/can.h"

/* Stubs for MCU / board globals referenced by Panda headers */
#define PANDA_CAN_CNT 3U

/* Minimal fake UID / OTP / flash backing arrays so CBMC can verify bounds */
static uint8_t cbmc_uid_mem[12] = {1,2,3,4,5,6,7,8,9,10,11,12};
static uint8_t cbmc_serial_mem[16] = "ASIUS-PANDA-0001";
static uint8_t cbmc_provision_mem[32] = {0};

#undef UID_BASE
#define UID_BASE ((uintptr_t)cbmc_uid_mem)
#undef DEVICE_SERIAL_NUMBER_ADDRESS
#define DEVICE_SERIAL_NUMBER_ADDRESS ((uintptr_t)cbmc_serial_mem)
#ifndef PROVISION_CHUNK_LEN
#define PROVISION_CHUNK_LEN 0x20U
#endif
static inline void get_provision_chunk(uint8_t *resp) {
  memcpy(resp, cbmc_provision_mem, PROVISION_CHUNK_LEN);
}

#ifndef GITVERSION
#define GITVERSION "cbmc-test-ver"
#endif

#ifndef ENTER_BOOTLOADER_MAGIC
#define ENTER_BOOTLOADER_MAGIC 0xdeadbeefU
#endif
#ifndef ENTER_SOFTLOADER_MAGIC
#define ENTER_SOFTLOADER_MAGIC 0xdeadc0deU
#endif

#endif  /* CBMC_PANDA_STUBS_H */
