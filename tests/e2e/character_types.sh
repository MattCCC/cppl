#!/usr/bin/env bash
# The character types as the integers Clang resolves them to (SPEC.md
# ARITH-003, ARITH-008, ARITH-014).
#
# Every function in fixtures/character_types.cpp is verified, the program runs
# and checks what each computes, and the erased program, compiled by Clang
# alone, runs the same. `wchar_t` is verified as the target resolves it: signed
# and 32 bits wide on x86_64 Linux, unsigned on AArch64 Linux, unsigned and 16
# bits wide under `-fshort-wchar`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/character-types.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/character_types.cpp" -o "$run/program" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-003, ARITH-008
    expect '^Function contracts proven: +7$'
    expect '^Defined operations proven: +2$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    "$run/program"
    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done

# SPEC: ARITH-014
# Whatever the target makes `wchar_t`, the claims hold, and each is proven of
# the type the target has.
for selected in --target=aarch64-linux-gnu --target=x86_64-linux-gnu -fshort-wchar; do
    "$CPPL" -std=c++20 "$selected" -c "$FIXTURES/character_types.cpp" -o "$run/object.o" --cppl-trust-report \
        > "$run/report"
    expect '^Function contracts proven: +7$'
done

# Before C++20 `char8_t` names no type, and Clang's refusal is the unit's.
status=0
"$CPPL" -std=c++17 "$FIXTURES/character_types.cpp" -o "$run/refused" > "$run/report" 2>&1 || status=$?
if [ "$status" -eq 0 ] || [ -e "$run/refused" ]; then
    echo 'a unit naming char8_t was accepted in C++17' >&2
    exit 1
fi
expect "character_types.cpp:[0-9]+:[0-9]+: error \\[cpp-semantic\\]: unknown type name 'char8_t'"
echo 'character types verified as the integers Clang resolves them to'
