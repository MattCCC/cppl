#!/usr/bin/env bash
# Signed shifts in the language mode the program is compiled in (SPEC.md
# ARITH-005, ARITH-014, 29.4, Annex T.5).
#
# fixtures/shift_modes.cpp shifts negative values and shifts past the greatest
# value, which C++20 defines and earlier modes do not. It is verified and run
# wherever the Clang driver compiles in C++20 or later, however that mode is
# selected, and refused, for what it shifts, wherever the driver compiles in an
# earlier one. A mode that cannot be established is refused outright.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/shift-modes.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

verify() {
    "$CPPL" "$@" "$FIXTURES/shift_modes.cpp" -o "$run/program" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-005, DEFINEDBEHAVIOR-005, EXPR-018
    expect '^Function contracts proven: +7$'
    expect '^Defined operations proven: +8$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"
}

refused() {
    local status=0
    "$CPPL" "$@" "$FIXTURES/shift_modes.cpp" -o "$run/refused" > "$run/report" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/refused" ]; then
        echo "shift_modes.cpp was accepted under: $*" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++20 c++23 c++26 gnu++20; do
    verify "-std=$standard"
    # SPEC: ERASE-003
    for written in 'return x << 2;' 'return x >> 1;' 'return x >> 31;' 'y <<= 2;' 'y >>= 31;'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done

# SPEC: ARITH-005, DEFINEDBEHAVIOR-005
# Before C++20 each shift owes what that mode defines, and none is proven.
operand="is not shown to be nonnegative"
overflow="is not shown to stay within 'int'"
for standard in c++17 gnu++17 c++14; do
    refused "-std=$standard"
    expect "shift_modes.cpp:17:12: error \\[kernel-rejection\\]: .*'quadrupled' .*negative shift operand: 'x' of 'x << 2' .*$operand"
    expect "shift_modes.cpp:25:12: error \\[kernel-rejection\\]: .*'wrapped' .*signed left shift overflow: 'x << 1' .*$overflow"
    expect "shift_modes.cpp:33:12: error \\[kernel-rejection\\]: .*'floor_half' .*negative shift operand: 'x' of 'x >> 1'"
    expect "shift_modes.cpp:47:12: error \\[kernel-rejection\\]: .*'sign_of' .*negative shift operand: 'x' of 'x >> 31'"
done

# SPEC: ARITH-014, TERM-001
# The mode is the one the driver compiles in, whatever selects it: a
# configuration file, or the driver's own default where nothing names one.
printf -- '-std=c++20\n' > "$run/cxx20.cfg"
printf -- '-std=c++17\n' > "$run/cxx17.cfg"
verify "--config=$run/cxx20.cfg"
refused "--config=$run/cxx17.cfg"
expect "negative shift operand"
refused "--config=$run/cxx20.cfg" -std=c++17
expect "negative shift operand"
default=$("$CLANG" -x c++ -E -dM /dev/null | sed -n 's/^#define __cplusplus \([0-9]*\)L$/\1/p')
if [ "$default" -ge 202002 ]; then
    verify
else
    refused
    expect "negative shift operand"
fi

# SPEC: ARITH-014
# A `__cplusplus` defined anew would name a mode Clang does not compile in, so
# the mode is not established and nothing is verified under either.
for defined in '-D__cplusplus=202002L' '-U__cplusplus'; do
    refused -std=c++17 "$defined"
    expect "is not verified: the Clang driver '.*' could not be asked which C\\+\\+ language mode it compiles the program in"
    if grep -q "negative shift operand" "$run/report"; then
        echo "a unit whose mode is not established was verified under $defined" >&2
        exit 1
    fi
done
echo 'signed shifts verified in the mode the program is compiled in'
