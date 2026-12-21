#!/usr/bin/env bash
# Independent crosscheck: compile the zero-libm C99 interval certifier at -O0 and -O2
# (no FMA, no builtins), require byte-identical output, and print it on stdout.
# Usage: crosscheck_c99.sh <scratch-dir>
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${1:?scratch dir}"
mkdir -p "$OUT"
F=(-std=c99 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror)
gcc -O0 "${F[@]}" "$HERE/certify_steklov_peanut_c99.c" -o "$OUT/c0"
gcc -O2 "${F[@]}" "$HERE/certify_steklov_peanut_c99.c" -o "$OUT/c2"
"$OUT/c0" > "$OUT/o0.txt"
"$OUT/c2" > "$OUT/o2.txt"
cmp -s "$OUT/o0.txt" "$OUT/o2.txt" || { echo "O0/O2 MISMATCH" >&2; exit 1; }
cat "$OUT/o2.txt"
