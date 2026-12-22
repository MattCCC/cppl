#!/usr/bin/env bash
# A law of a class, named as evidence by a proof of that class, is stated of
# the same object (SPEC.md LAW-006): `exact single(x);` and `let h =
# within(x);` supply the members of the object and the written arguments
# after them. The law speaks of this object only, and its object is never
# written.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/class-law-evidence.XXXXXX")

# SPEC: LAW-006, LAW-008
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/meter_$standard"
    report="$run/meter_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/class_law_evidence.cpp" -o "$binary" --cppl-trust-report > "$report"

    grep -Eq "^Laws proven: +2$" "$report"
    grep -Eq "^Proof declarations proven: +3$" "$report"
    grep -Eq "^Assumption-free claims: +5$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    "$binary"
done

# The independent checker accepts every proof.
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/class_law_evidence.cpp" "--cppl-emit-evidence=$run/meter.ev" > /dev/null
"$RECHECK" "$run/meter.ev" > "$run/recheck"
grep -Fq "0 rejected of 5 obligations" "$run/recheck"

# SPEC: LAW-006
if "$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/negative/class_law_evidence.cpp" > "$run/refused.log" 2>&1; then
    echo "a law of the class was applied to another value or to a written object" >&2
    exit 1
fi
for refusal in "19:9: error [proof-failure]: 'single' does not prove what proof 'other_value' claims" \
    "26:32: error [proof-failure]: proof 'single' is instantiated at more arguments than it quantifies over"; do
    if ! grep -Fq -- "class_law_evidence.cpp:$refusal" "$run/refused.log"; then
        echo "expected: $refusal" >&2
        cat "$run/refused.log" >&2
        exit 1
    fi
done
