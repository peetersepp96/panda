# Panda Firmware CBMC Formal Verification

Bounded model checking (CBMC) harnesses for the pure C modules of Asius's Panda firmware fork (`asiusai/panda`, base commit `94393d4`). Production files under `board/` are unmodified.

## Run

```bash
export PATH="$HOME/.local/bin:$PATH"
./tests/cbmc/run_cbmc.sh
```

Set `OPENDBC_PATH` if `opendbc` is not installed in Python or next to this repository.

## Coverage

| File | Target | Proved Properties |
| --- | --- | --- |
| `proof_can_ring.c` | `board/drivers/can_common.h` | Ring-buffer FIFO order, wrap-around, full-queue rejection, XOR checksum roundtrip & flip detection, `can_send` safety-hook gate + MPU window + OOB bus guard, harness orientation bijection |
| `proof_can_comms.c` | `board/can_comms.h` | Arbitrary 2-chunk CAN/CAN-FD reassembly, 64-byte chunked reads, bug witness for overlapping `memcpy` at `can_comms.h:56` |
| `proof_spi.c` | `board/drivers/spi.h`, `board/crc.h` | IEEE 802.3 CRC-32 vector, symbolic `spi_process_request` length/CRC/buffer bounds over all 256 endpoints, repeat-ID idempotency, `spi_cs_rising` transfer state machine |
| `proof_main_comms.c` | `board/main_comms.h`, `board/sys/faults.h`, `board/drivers/bootkick.h`, `board/stm32h7/board.h` | Release-build (`!ALLOW_DEBUG`) control-handler bounds & car-mode gating (`0xd1/0`, `0xdf`, `0xe7`, `0xf8`), permanent-fault latching, Asius `wake_on_can` bootkick trigger, Asius v0/v6 Cuatro ADC detection, plus bug witnesses for `0xc5` and `0xd3` |
| `proof_flasher.c` | `board/flasher.h` | Soft-flasher control-handler bounds, sector-0 protection, lock enforcement, plus bug witnesses for `comms_endpoint2_write` |
| `proof_crypto.c` | `board/crypto/{sha,rsa}.c`, `board/bootstub.c` | FIPS 180-4 SHA-1(`"abc"`), `RSA_verify` parameter rejection, plus bug witnesses for signed `<< 24` UB and the 16 MB flash-size typo in `bootstub.c:52` |

## Confirmed Bug Witnesses

1. **Release-build relay bypass (`board/main_comms.h:158-161`):** `case 0xc5: // DEBUG: drive relay` is not guarded by `#ifdef ALLOW_DEBUG`, `is_car_safety_mode()`, or `(faults & PERMANENT_FAULTS) == 0U`. A host can drive the intercept and ignition relays in release builds even in `SAFETY_SILENT` after a permanent fault.
2. **Unchecked `app_start[0]` in `0xd3`/`0xd4` (`board/main_comms.h:205-221`):** reads `&code[code_len]` and `&code[code_len + 64]` with no bounds check on `app_start[0]`.
3. **Bootstub 16 MB length-check typo (`board/bootstub.c:52`):** upper bound uses `0x1000000` (16 MB) instead of STM32H7 flash size `0x100000` (1 MB, `0xE0000` app region), allowing a corrupt length header to read past flash into a BusFault before `fail()`.
4. **Flasher endpoint 2 NULL dereference & missing upper bound (`board/flasher.h:111-118`):** `comms_endpoint2_write` writes through `prog_ptr` without checking `unlocked`, `prog_ptr != NULL`, or flash end.
5. **Overlapping `memcpy` UB (`board/can_comms.h:56`):** `comms_can_read` shifts remaining tail bytes with `memcpy` instead of `memmove` when `2 * overflow_len < can_read_buffer.ptr` (masked on STM32 today by `board/libc.h`'s forward-copy `memcpy` with `-fno-builtin`, but C11 UB under standard `memcpy`).
6. **Signed left-shift UB in bootstub crypto (`board/crypto/sha.c:43`, `board/crypto/rsa.c:107`):** `*p++ << 24` and `inout[...] << 24` shift promoted signed `int` into/past the sign bit whenever a 4-byte word starts with a byte `>= 0x80`.
