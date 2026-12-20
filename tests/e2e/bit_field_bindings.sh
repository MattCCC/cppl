#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011, COVERAGE-009, ARITH-008
# A structured binding of a class with bit-fields (C++ [dcl.struct.bind]): each
# name designates the bit-field itself, of the object a reference names or of
# the copy a binding by value declares. A read through a name is the
# bit-field's value, promoted by its width; a write through one is a store
# that owes that the width holds the value, and reaches the original exactly
# where C++ says. Every contract is proven with nothing unresolved and nothing
# trusted in each language mode, and the program and its erasure print what
# was proven. The refused counterparts are driven by
# `negative/bit_field_bindings.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-field-bindings.XXXXXX")
expected='11 15 3 9 6 17 12 12 -7 -16 15 13 15'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bit_field_bindings.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +14$' "$run/report"
    # Among them, the stores into the bit-fields, each shown to fit.
    grep -Eq '^Defined operations proven: +31$' "$run/report"
    grep -Eq '^Loop invariants proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    grep -Fq 'auto& [low, high] = bits;' "$run/runtime.cpp"
    grep -Fq 'auto& [ready, mode, delta] = flags;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'names bound to bit-fields proven to read and store the bit-fields themselves in every language mode'
