#!/usr/bin/env bash
# Check the entire Rocq input module against fresh optimized object code.
# Supplying a build object requires it to match as well.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
source tools/formal/native_source_lib.sh
[[ $# -le 1 ]] || { echo "usage: $0 [linear.cpp.o]" >&2; exit 2; }
native_inventory "$root"
symbol=_ZN4cppl6kernel12_GLOBAL__N_17Builder8subtractERKNS1_10ExpressionES5_
clone=_ZN4cppl6kernel6detail12OrderedTableIjnSt4lessIjEE5cloneERKSt10unique_ptrINS5_4NodeESt14default_deleteIS7_EEPS7_
disassemble() {
    "${LLVM_OBJDUMP:-llvm-objdump}" -stdr --line-numbers --disassemble-symbols="$symbol,$clone" \
        --section=.text --section=".text.$clone" --section=.rodata.str1.1 "$1"
}
flags=(-D_GLIBCXX_ASSERTIONS -D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_FAST
    -I"$root/kernel/include" -O2 -g -DNDEBUG -std=c++23 -fstack-protector-strong
    -fcf-protection=full -fPIE -fstack-clash-protection -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3)
"${CXX:-clang++}" "${flags[@]}" -Xclang -fdump-record-layouts -fsyntax-only \
    "$root/kernel/src/check.cpp" "$root/kernel/src/linear.cpp" |
    bash tests/formal/native_container_transport.sh
"${CXX:-clang++}" "${flags[@]}" -c "$root/kernel/src/linear.cpp" -o - |
    disassemble - | bash tests/formal/native_wide_transport.sh "$symbol" "$clone"
if [[ $# == 1 ]]; then
    [[ -f $1 && $1 != -* ]] || { echo "expected a regular build object" >&2; exit 2; }
    disassemble "$1" | bash tests/formal/native_wide_transport.sh "$symbol" "$clone"
fi
native_inventory "$root"
printf '%s\n' 'Builder subtraction, empty clone and diagnostics match the Rocq inputs (599 instruction bytes, 11 relocations, two literals).'
