#!/usr/bin/env bash
# `exact` with evidence that states the goal behind premises (SPEC.md PROOF-012,
# PROOF-016). Each premise is established where the statement stands and the
# kernel checks the evidence for it; the proof syntax is erased and the program
# runs. The refused twins are driven by `negative/exact_premises.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exact-premises.XXXXXX")

# SPEC: PROOF-012, PROOF-016
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/exact_premises_$standard"
    report="$run/exact_premises_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/exact_premises.cpp" -o "$binary" --cppl-trust-report > "$report"

    grep -Eq "^Laws proven: +3$" "$report"
    grep -Eq "^Proof declarations proven: +6$" "$report"
    grep -Eq "^  assumption-free: +6$" "$report"
    grep -Eq "^Laws trusted: +0$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"

    output=$("$binary")
    if [ "$output" != "41" ]; then
        echo "expected the verified program to print 41, got '$output'" >&2
        exit 1
    fi
done

# Without the premise it names, `step` has nothing its premise follows from:
# the premise is established from scope, never supposed.
sed -e 's/^    assume small : x < 10u;$//' "$FIXTURES/exact_premises.cpp" > "$run/without_premise.cpp"
if "$CPPL" -std=c++20 "$run/without_premise.cpp" -o "$run/without_premise" > "$run/without_premise.log" 2>&1; then
    echo "exact was accepted without the premise its evidence needs" >&2
    exit 1
fi
grep -qF "'step' establishes the goal only under premises not proven here" "$run/without_premise.log"

# The erased program keeps no trace of the proof statements.
"$CPPL" -std=c++20 "$FIXTURES/exact_premises.cpp" -o "$run/erased" "--cppl-emit-projection=$run/runtime.cpp" > /dev/null
grep -q 'clamp(clamp(41u, 0u, 50u), 0u, 50u)' "$run/runtime.cpp"
if grep -qE '(^|[^a-z_])exact [a-z_]+\(' "$run/runtime.cpp"; then
    echo "an exact statement survived erasure" >&2
    exit 1
fi

echo "exact establishes the premises of its evidence in scope, the kernel checks each, and the program runs"
