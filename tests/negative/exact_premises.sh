#!/usr/bin/env bash
# What `exact` cannot let through when its evidence states the goal behind
# premises (SPEC.md PROOF-012, PROOF-016). Each program is one step past the
# boundary and must be refused for that reason. The accepted twin is
# `fixtures/exact_premises.cpp`, driven by `e2e/exact_premises.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exact-premises.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

premises="error [proof-failure]: 'step' establishes the goal only under premises not proven here"

# SPEC: PROOF-016
# The premise does not follow from what stands where `exact` is written. Each
# refusal ends with where the Law's author wrote it.
refuse exact_premise_unproven "exact_premise_unproven.cpp:12:5: $premises" \
    "every premise before its conclusion must be proven where 'exact' stands (SPEC.md PROOF-016)" \
    "exact_premise_unproven.cpp:5:5"

# A disjunction establishes neither side alone (PROOFSRC-004).
refuse exact_premise_one_side "exact_premise_one_side.cpp:13:5: $premises" \
    "exact_premise_one_side.cpp:6:5"

# SPEC: PROOF-015
# A premise assumed inside a `let` body is out of scope after it.
refuse exact_premise_out_of_scope "exact_premise_out_of_scope.cpp:18:5: $premises" \
    "exact_premise_out_of_scope.cpp:7:5"

# SPEC: PROOF-012
# Establishing the premises never changes what the evidence concludes.
refuse exact_premise_wrong_conclusion \
    "exact_premise_wrong_conclusion.cpp:12:5: error [proof-failure]: 'step' does not prove what proof 'other_conclusion' claims"

echo 'exact refused wherever a premise of its evidence is not established in scope'
