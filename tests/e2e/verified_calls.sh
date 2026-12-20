#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/verified-calls.XXXXXX")
# SPEC: CONTRACT-006
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/verified_calls.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +18$' "$run/report"
    grep -Eq '^Call preconditions proven: +8$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    grep -Fq 'return inc(inc(x));' "$run/runtime.cpp"
    grep -Fq 'return bump_one(bump_zero(x));' "$run/runtime.cpp"
    if grep -Eq '\b(verified|ensures|expects|assert)\b' "$run/runtime.cpp"; then
        echo 'contract syntax or runtime checks survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"

    # SPEC: CONTRACT-001, CONTRACT-002, VERIFIED-014, VERIFIED-020, VERIFIED-025,
    # LOOP-002, LOOP-005, LOOP-006, CORRECT-002, CORRECT-006
    "$CPPL" "-std=$standard" "$FIXTURES/conditional_contracts.cpp" -o "$run/conditional" \
        --cppl-trust-report "--cppl-emit-projection=$run/conditional.cpp" > "$run/report" 2> "$run/warnings"
    grep -Eq '^Function contracts proven: +8$' "$run/report"
    grep -Eq '^  partial correctness only: +2$' "$run/report"
    grep -Eq '^Call preconditions proven: +3$' "$run/report"
    grep -Eq '^Loop invariants proven: +10$' "$run/report"
    grep -Eq '^Loop measures proven: +2$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Fq "the contract of 'from_loop' is proven for partial correctness only" "$run/warnings"
    grep -Fq "the contract of 'partial_client' is proven for partial correctness only" "$run/warnings"
    test "$(grep -cF 'warning [partial-correctness]' "$run/warnings")" = 2
    grep -Fq 'return bounded(value);' "$run/conditional.cpp"
    grep -Fq 'value = limit(x);' "$run/conditional.cpp"
    if grep -Eq '\b(verified|pure|expects|ensures|decreases|invariant|assert)\b' "$run/conditional.cpp"; then
        exit 1
    fi
    "$run/conditional"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/conditional.cpp" -o "$run/native"
    "$run/native"

    # SPEC: FORALL-001, CLASS-008, CONTRACT-009, VERIFIED-014, LOOP-005.
    "$CPPL" "-std=$standard" "$FIXTURES/quantified_contracts.cpp" -o "$run/quantified" \
        --cppl-trust-report "--cppl-emit-projection=$run/quantified.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +11$' "$run/report"
    grep -Eq '^Call preconditions proven: +5$' "$run/report"
    grep -Eq '^Loop invariants proven: +3$' "$run/report"
    grep -Eq '^Loop measures proven: +2$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Fq 'reset(x);' "$run/quantified.cpp"
    grep -Fq 'return check(v, c);' "$run/quantified.cpp"
    if grep -Eq '\b(verified|forall|expects|ensures|decreases|invariant|assert)\b' "$run/quantified.cpp"; then
        exit 1
    fi
    "$run/quantified"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/quantified.cpp" -o "$run/plain"
    "$run/plain"
done
echo 'verified calls compose contracts while preserving native calls'
