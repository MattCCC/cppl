#!/usr/bin/env bash
# SPEC: ABI-001, ABI-002, ABI-003, ABI-005, ERASE-010, ERASEMATRIX-002, DEP-004, DEP-005, DECLCOVER-023
# TRUST.md TCB-ABI-001, TCB-ERASE-002, TCB-ERASE-007, TCB-ERASE-008
#
# C++L verification metadata changes no native ABI.
#
# `fixtures/equivalence/abi_library.cpp` states its interface with refinement
# types, contracts and a law. `abi_client.cpp` is ordinary C++, compiled by
# Clang alone, that declares the same interface with the base types the
# refinements lower to. In every supported standard and at both optimization
# levels:
#
#   - the library is the text of its erasure written by hand,
#     `abi_library.reference.cpp`, and compiles to exactly its code: the same
#     symbols under the same mangled names, the same layouts and the same
#     calling conventions;
#   - the client links against the C++L-compiled library, which it could not do
#     if a refinement had reached a mangled name, and calls it: records passed
#     in registers and through memory, by value and by reference, returned by
#     value, and a C-linkage function;
#   - both sides agree on the size, alignment and member offsets of the records
#     whose members are refined;
#   - the client sees the same results through the reference library.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/equivalence"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/abi-equivalence.XXXXXX")

expected=$'42 42 42 0 100 64 5 9 9 3 6\n1'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -c "$FIXTURES/abi_library.cpp" -o "$run/verified-$standard.o" --cppl-trust-report \
        "--cppl-emit-projection=$run/verified-$standard.runtime.ii" > "$run/verified-$standard.report"
    # The program compiled is the erasure by hand, token for token.
    tokens "$run/verified-$standard.tokens" "$CLANG" "$standard" "$run/verified-$standard.runtime.ii"
    tokens "$run/reference-$standard.tokens" "$CLANG" "$standard" "$FIXTURES/abi_library.reference.cpp"
    same_text "abi_library ($standard)" "$run/verified-$standard.tokens" "$run/reference-$standard.tokens"
    grep -Eq '^Laws proven: +1$' "$run/verified-$standard.report"
    grep -Eq '^Function contracts proven: +9$' "$run/verified-$standard.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/verified-$standard.report"

    for level in -O0 -O2; do
        base="$run/$standard$level"

        assembly "$base.library" "$CPPL" "-std=$standard" "$level" "$FIXTURES/abi_library.cpp"
        assembly "$base.reference" "$CLANG" "-std=$standard" "$level" "$FIXTURES/abi_library.reference.cpp"
        same_code "abi_library ($standard, $level)" "$base.library" "$base.reference"

        # No refinement's name reaches a symbol, a section or a datum.
        if grep -Eq 'NonNegative|Percentage|Positive|Small|Index' "$base.library"; then
            echo "a refinement name reached the code of abi_library ($standard, $level)" >&2
            exit 1
        fi

        "$CPPL" "-std=$standard" "$level" -c "$FIXTURES/abi_library.cpp" -o "$base.library.o"
        "$CLANG" "-std=$standard" "$level" -c "$FIXTURES/abi_library.reference.cpp" -o "$base.reference.o"
        "$CLANG" "-std=$standard" "$level" -c "$FIXTURES/abi_client.cpp" -o "$base.client.o"
        "$CLANG" "$base.library.o" "$base.client.o" -o "$base.with-library"
        "$CLANG" "$base.reference.o" "$base.client.o" -o "$base.with-reference"
        # Reverse the boundary too. A separately verified client uses an
        # ordinary C++ declaration and the hand-written library object.
        "$CPPL" "-std=$standard" "$level" -c "$FIXTURES/abi_reverse.cpp" -o "$base.reverse.o"
        "$CLANG" "$base.reference.o" "$base.reverse.o" -o "$base.reverse"
        "$base.reverse"

        output=$("$base.with-library")
        if [ "$output" != "$expected" ]; then
            printf 'the ordinary client saw\n%s\nthrough the C++L library (%s, %s), expected\n%s\n' \
                "$output" "$standard" "$level" "$expected" >&2
            exit 1
        fi
        if [ "$("$base.with-reference")" != "$output" ]; then
            echo "the client behaves differently through the reference library ($standard, $level)" >&2
            exit 1
        fi
    done
done

# SPEC: ABI-001, ABI-002, ERASE-010, ERASE-011, ERASEMATRIX-003.
# No target headers or libraries are needed. Compare the actual code
# produced for each ABI, including the target width of unsigned long,
# the aligned return object, C linkage and an indirect call. Execute
# the independent client only on the current host.
targets=(x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu x86_64-pc-windows-msvc
         arm64-apple-macosx11.0.0 x86_64-apple-macosx11.0.0)
for standard in c++17 c++20 c++23 c++26; do
    for level in -O0 -O2; do
        base="$run/native-$standard$level"
        "$CLANG" "-std=$standard" "$level" -c "$FIXTURES/abi_target_client.cpp" -o "$base.client.o"
        "$CPPL" "-std=$standard" "$level" -c "$FIXTURES/abi_targets.cpp" -o "$base.checked.o"
        "$CLANG" "-std=$standard" "$level" -c "$FIXTURES/abi_targets.reference.cpp" -o "$base.reference.o"
        for variant in checked reference; do
            "$CLANG" "$base.client.o" "$base.$variant.o" -o "$base.$variant"
            "$base.$variant"
        done

        for target in "${targets[@]}"; do
            cross="$run/$target-$standard$level"
            flags=("-std=$standard" "$level" "--target=$target" -nostdinc++)
            assembly "$cross.checked" "$CPPL" "${flags[@]}" "$FIXTURES/abi_targets.cpp" \
                --cppl-trust-report > "$cross.report"
            grep -Eq '^Function contracts proven: +4$' "$cross.report"
            grep -Eq '^Laws proven: +1$' "$cross.report"
            grep -Eq '^Unresolved obligations: +0$' "$cross.report"
            assembly "$cross.reference" "$CLANG" "${flags[@]}" "$FIXTURES/abi_targets.reference.cpp"
            same_code "abi_targets ($target, $standard, $level)" "$cross.checked" "$cross.reference"
        done
    done
done

echo 'C++L verification metadata changes no mangled name, layout or calling convention in c++17, c++20, c++23 and c++26'
