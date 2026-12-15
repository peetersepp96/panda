#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
CBMC="${CBMC:-$(command -v cbmc || echo "$HOME/.local/bin/cbmc")}"

if [[ ! -x "$CBMC" ]]; then
  echo "error: cbmc binary not found (set CBMC=/path/to/cbmc)" >&2
  exit 1
fi

# Locate opendbc headers (same order as tests/libpanda/SConscript)
if [[ -z "${OPENDBC_PATH:-}" ]]; then
  if python3 -c "import opendbc" >/dev/null 2>&1; then
    OPENDBC_PATH="$(python3 -c 'import opendbc; print(opendbc.INCLUDE_PATH)')"
  elif [[ -d "${REPO_ROOT}/../opendbc_repo/opendbc/safety" ]]; then
    OPENDBC_PATH="${REPO_ROOT}/../opendbc_repo"
  elif [[ -d "/home/john/asius/openpilot/opendbc_repo/opendbc/safety" ]]; then
    OPENDBC_PATH="/home/john/asius/openpilot/opendbc_repo"
  else
    echo "error: opendbc headers not found (set OPENDBC_PATH)" >&2
    exit 1
  fi
fi

echo "CBMC: $("$CBMC" --version)"
echo "OPENDBC_PATH: ${OPENDBC_PATH}"

COMMON_FLAGS=(
  --bounds-check
  --pointer-check
  --memory-leak-check
  --div-by-zero-check
  --signed-overflow-check
  --undefined-shift-check
  --pointer-overflow-check
  --unwinding-assertions
  --object-bits 10
  -I"${REPO_ROOT}"
  -I"${REPO_ROOT}/board"
  -I"${OPENDBC_PATH}"
)

PASSED=0
BUGS_CONFIRMED=0
FAILED=0

run_proof() {
  local file="$1"
  local func="$2"
  shift 2
  local t0 t1 ms
  t0=$(date +%s%3N)
  if "$CBMC" "${COMMON_FLAGS[@]}" "$@" --function "$func" "${SCRIPT_DIR}/${file}" >/tmp/cbmc_panda_out.txt 2>&1; then
    t1=$(date +%s%3N)
    ms=$((t1 - t0))
    printf "%-48s PASS (%5d ms)\n" "$func" "$ms"
    PASSED=$((PASSED + 1))
  else
    t1=$(date +%s%3N)
    ms=$((t1 - t0))
    printf "%-48s FAIL (%5d ms)\n" "$func" "$ms"
    tail -n 30 /tmp/cbmc_panda_out.txt
    FAILED=$((FAILED + 1))
  fi
}

run_bug_witness() {
  local file="$1"
  local func="$2"
  shift 2
  local t0 t1 ms rc=0
  t0=$(date +%s%3N)
  "$CBMC" "${COMMON_FLAGS[@]}" "$@" --function "$func" "${SCRIPT_DIR}/${file}" >/tmp/cbmc_panda_out.txt 2>&1 || rc=$?
  t1=$(date +%s%3N)
  ms=$((t1 - t0))
  if [[ "$rc" -eq 10 ]]; then
    printf "%-48s CONFIRMED BUG (%5d ms)\n" "$func" "$ms"
    BUGS_CONFIRMED=$((BUGS_CONFIRMED + 1))
  else
    printf "%-48s UNEXPECTED rc=%d (%5d ms)\n" "$func" "$rc" "$ms"
    tail -n 30 /tmp/cbmc_panda_out.txt
    FAILED=$((FAILED + 1))
  fi
}

echo "== Panda CAN ring & safety gate (board/drivers/can_common.h) =="
run_proof proof_can_ring.c proof_can_ring_push_pop_fifo --unwind 10
run_proof proof_can_ring.c proof_can_checksum_roundtrip --unwind 72
run_proof proof_can_ring.c proof_can_send_safety_gate --unwind 72
run_proof proof_can_ring.c proof_can_orientation_bijection --unwind 10

echo "== Panda CAN chunking & reassembly (board/can_comms.h) =="
run_proof proof_can_comms.c proof_comms_can_write_reassembly --unwind 4 --sat-solver cadical
run_proof proof_can_comms.c proof_comms_can_read_chunking --unwind 4 --sat-solver cadical
run_bug_witness proof_can_comms.c bug_witness_can_read_overlapping_memcpy --unwind 4

echo "== Panda SPI framing & CRC-32 (board/drivers/spi.h, board/crc.h) =="
run_proof proof_spi.c proof_crc32_known_vector --unwindset crc32_init.0:257,crc32_init.1:257 --unwind 20
run_proof proof_spi.c proof_spi_process_request_bounds -DCBMC_FAST_CRC32 --unwind 65 --sat-solver cadical
run_proof proof_spi.c proof_spi_repeat_idempotency -DCBMC_FAST_CRC32 --unwind 40 --sat-solver cadical
run_proof proof_spi.c proof_spi_cs_rising_state_machine --unwindset crc32_init.0:257,crc32_init.1:257 --unwind 40 --sat-solver cadical

echo "== Panda control handler, faults, bootkick, Asius board ID =="
run_proof proof_main_comms.c proof_main_comms_release_bounds --unwind 70 --sat-solver cadical
run_proof proof_main_comms.c proof_faults_permanent_sticky -DCBMC_TEST_PERMANENT_FAULTS --unwind 10
run_proof proof_main_comms.c proof_bootkick_wake_on_can --unwind 30
run_proof proof_main_comms.c proof_asius_board_detection --unwind 5
run_bug_witness proof_main_comms.c bug_witness_main_comms_0xc5_release_relay_bypass --unwind 10
run_bug_witness proof_main_comms.c bug_witness_main_comms_0xd3_unchecked_code_len --unwind 10

echo "== Panda soft-flasher (board/flasher.h) =="
run_proof proof_flasher.c proof_flasher_control_bounds --unwind 40
run_bug_witness proof_flasher.c bug_witness_flasher_ep2_null_prog_ptr --unwind 10
run_bug_witness proof_flasher.c bug_witness_flasher_ep2_no_upper_bound --unwind 10

echo "== Panda bootstub crypto & length check (board/crypto/{sha,rsa}.c, bootstub.c) =="
run_proof proof_crypto.c proof_sha1_fips_abc --unwind 85
run_proof proof_crypto.c proof_rsa_verify_param_rejection --unwind 10
run_bug_witness proof_crypto.c bug_witness_sha1_signed_shift_ub --unwind 85
run_bug_witness proof_crypto.c bug_witness_rsa_signed_shift_ub --unwind 135
run_bug_witness proof_crypto.c bug_witness_bootstub_len_check_16mb_typo --unwind 5

echo ""
echo "Summary: ${PASSED} passed, ${BUGS_CONFIRMED} bugs confirmed, ${FAILED} unexpected failures"
rm -f /tmp/cbmc_panda_out.txt
exit "$FAILED"
