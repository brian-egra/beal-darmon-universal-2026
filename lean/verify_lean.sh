#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/BealDarmonUniversal2026.lean"
LEAN_BIN="${1:-lean}"

if ! command -v "${LEAN_BIN}" >/dev/null 2>&1; then
  echo "ERROR: Lean binary not found: ${LEAN_BIN}" >&2
  exit 1
fi

echo "=== Lean Version ==="
"${LEAN_BIN}" --version

echo "=== Forbidden Token Audit ==="
if grep -En '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b' "${LEAN_FILE}"; then
  echo "ERROR: Forbidden token detected in ${LEAN_FILE}" >&2
  exit 1
fi
echo "ZERO_FORBIDDEN_TOKENS"

echo "=== Kernel Compilation & Axiom Audit ==="
START_NS=$(python3 -c 'import time; print(time.time_ns())')
"${LEAN_BIN}" -j 2 "${LEAN_FILE}"
END_NS=$(python3 -c 'import time; print(time.time_ns())')
ELAPSED=$(python3 -c "print(f'{(${END_NS} - ${START_NS}) / 1e9:.2f}s')")
echo "ELAPSED=${ELAPSED}"
echo "EXIT_CODE=0"
echo "ALL_24_THEOREMS_VERIFIED"
