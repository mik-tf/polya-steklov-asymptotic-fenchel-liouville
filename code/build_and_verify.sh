#!/usr/bin/env bash
set -euo pipefail

# Build and verify the C99 certifier and the exact verifier for polya-steklov-asymptotic-fenchel-liouville.
# Enforces MT-401 on code/certify_steklov_peanut_c99.c:
#   - -ffp-contract=off -mno-fma -fno-builtin -frounding-math
#   - zero libm dynamic linkage (readelf -d / ldd)
#   - FMA=0 in objdump -d for both -O0 and -O2
#   - byte-identical -O0 == -O2 output verified by sha256sum
#
# Run from the paper directory (containing code/ and results/).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPER_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
BUILD_DIR="${BUILD_DIR:-${PAPER_DIR}/.build_verify}"
mkdir -p "${BUILD_DIR}" "${PAPER_DIR}/results"

LOG="${PAPER_DIR}/results/build_and_parity.log"
C99_LOG="${PAPER_DIR}/code/c99_build_check.log"
: > "${LOG}"
: > "${C99_LOG}"

log() {
  printf '%s\n' "$*" | tee -a "${LOG}"
}

check_fma_zero() {
  local bin="$1"
  local label="$2"
  local hits
  hits="$(objdump -d "${bin}" | grep -iE '\bv?fn?m(add|sub)' || true)"
  if [[ -n "${hits}" ]]; then
    log "FAIL ${label}: FMA instructions detected!"
    printf '%s\n' "${hits}" | head -n 10 >> "${LOG}"
    exit 1
  fi
  log "[PASS] ${label}: FMA=0"
}

log "=== Build & Parity Verification ($(date -u +%Y-%m-%dT%H:%M:%SZ)) ==="
log "Host: $(hostname) ($(uname -m))"
log "GCC: $(gcc --version | head -n 1)"

# 1. Standalone C99 zero-libm directed-rounding interval certifier (MT-401)
C99_FLAGS=(-std=c99 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror)
gcc -O0 "${C99_FLAGS[@]}" "${PAPER_DIR}/code/certify_steklov_peanut_c99.c" -o "${BUILD_DIR}/cert_O0"
gcc -O2 "${C99_FLAGS[@]}" "${PAPER_DIR}/code/certify_steklov_peanut_c99.c" -o "${BUILD_DIR}/cert_O2"

if readelf -d "${BUILD_DIR}/cert_O2" | grep -qi 'libm\.so'; then
  log "FAIL certify_steklov_peanut_c99: libm.so linked!"
  exit 1
fi
log "[PASS] certify_steklov_peanut_c99: zero libm linkage (readelf -d clean)"

check_fma_zero "${BUILD_DIR}/cert_O0" "certify_steklov_peanut_c99 -O0"
check_fma_zero "${BUILD_DIR}/cert_O2" "certify_steklov_peanut_c99 -O2"

"${BUILD_DIR}/cert_O0" > "${BUILD_DIR}/cert_O0.txt"
"${BUILD_DIR}/cert_O2" > "${BUILD_DIR}/cert_O2.txt"
SHA_O0="$(sha256sum "${BUILD_DIR}/cert_O0.txt" | awk '{print $1}')"
SHA_O2="$(sha256sum "${BUILD_DIR}/cert_O2.txt" | awk '{print $1}')"
if [[ "${SHA_O0}" != "${SHA_O2}" ]]; then
  log "FAIL certify_steklov_peanut_c99: O0 vs O2 SHA-256 mismatch (${SHA_O0} vs ${SHA_O2})"
  exit 1
fi
cp "${BUILD_DIR}/cert_O2.txt" "${PAPER_DIR}/results/certify_steklov_peanut_c99.txt"
log "[PASS] certify_steklov_peanut_c99: -O0 == -O2 byte-identical (sha256=${SHA_O2})"

cat > "${C99_LOG}" <<EOF
certify_steklov_peanut_c99.c MT-401 verification record
flags: -std=c99 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror (no -lm)
libm_linked: 0
FMA=0 (-O0 and -O2 objdump -d verified)
-O0 == -O2 (byte-identical sha256)
sha256_O0: ${SHA_O0}
sha256_O2: ${SHA_O2}
EOF

# 2. Exact rational Python verifier
python3 -I "${PAPER_DIR}/code/verify_steklov_constants_exact.py" > "${PAPER_DIR}/results/verify_steklov_constants_exact.txt"
log "[PASS] verify_steklov_constants_exact.py completed"

# 3. SHA-256 digests of code/, lean/ and results/ (excluding the digest file itself and the run log)
( cd "${PAPER_DIR}" && find code lean results -type f ! -name SHA256SUMS.txt ! -name build_and_parity.log ! -path '*/.lake/*' ! -path '*/build/*' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS.txt )
log "[PASS] results/SHA256SUMS.txt written"

rm -rf "${BUILD_DIR}"
log "ALL BUILD AND PARITY CHECKS PASSED."
