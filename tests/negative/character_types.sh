#!/usr/bin/env bash
# What the character types cannot let through (SPEC.md ARITH-003, ARITH-008,
# ARITH-014).
#
# A character is the integer Clang resolves it to: it promotes as Clang
# records, a conversion to a narrower one reduces, and whether a `wchar_t` may
# be negative is the target's. Each program here claims otherwise and is
# refused for it. Its accepted twin is in `fixtures/character_types.cpp`,
# driven by `e2e/character_types.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/character-types.XXXXXX")

refuse() {
    local name="$1"
    local diagnostic="$2"
    shift 2
    local status=0
    "$CPPL" "$@" --cppl-trust-report -c "$FIXTURES/$name.cpp" -o "$run/$name.o" > "$run/$name.log" 2>&1 ||
        status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/$name.o" ]; then
        echo "$name was accepted under: $*" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -qF "$diagnostic" "$run/$name.log"; then
        echo "$name did not fail for the stated reason: $diagnostic" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

for standard in c++20 c++23 c++26; do
    # SPEC: ARITH-003
    refuse chars_wrapped_unit \
        "chars_wrapped_unit.cpp:7:12: error [kernel-rejection]: return path 'next_unit path 1' does not satisfy its contract" \
        "-std=$standard"
    # SPEC: ARITH-008
    refuse chars_narrowed \
        "chars_narrowed.cpp:7:34: error [proof-failure]: verified function 'narrowed' does not satisfy its contract" \
        "-std=$standard"
    # SPEC: ARITH-014
    # `wchar_t` is signed on x86_64 Linux, so a negative one exists there.
    refuse chars_wide_sign \
        "chars_wide_sign.cpp:9:12: error [proof-failure]: verified function 'nonnegative' does not satisfy its contract" \
        "-std=$standard" --target=x86_64-linux-gnu
done

# On AArch64 Linux the same claim is true: `wchar_t` is unsigned there, and the
# proof is made for the type the target has, never another's.
"$CPPL" -std=c++20 --target=aarch64-linux-gnu --cppl-trust-report -c "$FIXTURES/chars_wide_sign.cpp" \
    -o "$run/unsigned.o" > "$run/unsigned.log"
grep -Eq '^Function contracts proven: +1$' "$run/unsigned.log" || {
    echo 'the claim true of an unsigned wchar_t was not proven for AArch64' >&2
    cat "$run/unsigned.log" >&2
    exit 1
}
echo 'character types refused at every boundary'
