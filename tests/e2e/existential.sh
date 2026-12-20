#!/usr/bin/env bash
# SPEC: EXISTS-001, EXISTS-002, EXISTS-003
#
# Existential quantification, end to end: every existential in
# `fixtures/equivalence/existential.cpp` is established by a concrete witness
# the kernel checks, or used by opening it, nothing rests on an assumption, and
# no existential reaches the runtime program. That the program is the same text
# and code as its erasure by hand is `e2e/erasure_equivalence.sh`; the refusals
# are `negative/existential.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/existential.XXXXXX")

expect() {
    local pattern="$1" report="$2"
    if ! grep -Eq "$pattern" "$report"; then
        echo "the report does not state: $pattern" >&2
        cat "$report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    base="$run/existential-$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/equivalence/existential.cpp" -o "$base" --cppl-trust-report \
        "--cppl-emit-projection=$base.runtime.ii" > "$base.report"

    # Five laws closed by automation's witnesses, two proofs by `exact`, two
    # contracts and a call precondition stating existentials.
    expect '^Laws proven: +5$' "$base.report"
    expect '^  assumption-free: +5$' "$base.report"
    expect '^Proof declarations proven: +2$' "$base.report"
    expect '^Function contracts proven: +2$' "$base.report"
    expect '^Call preconditions proven: +1$' "$base.report"
    expect '^Unresolved obligations: +0$' "$base.report"
    expect '^Laws trusted: +0$' "$base.report"
    expect '^Trust-dependent claims: +0$' "$base.report"
    expect '^Trusted external axioms: +0$' "$base.report"
    expect '^Trusted solvers: +0$' "$base.report"
    expect '^Formal core version: +cppl-core-0\.18\.0$' "$base.report"

    output=$("$base")
    if [ "$output" != "6 41" ]; then
        echo "expected the verified program to print '6 41', got '$output' ($standard)" >&2
        exit 1
    fi

    # No quantifier, clause or proof reaches the runtime program, and nothing
    # stands in it for a witness. Line markers name source files, whose paths
    # may contain any word.
    if program=$(grep -v '^# [0-9]' "$base.runtime.ii") &&
        grep -Eq '(^|[^_[:alnum:]])exists *\(|expects *\(|ensures *\(|proves *\(|__cppl_' <<< "$program"; then
        echo "an existential or a proof construct survived into the erased translation unit ($standard)" >&2
        exit 1
    fi

    # SPEC: LOOP-009. The invariant carries a quantified witness.
    "$CPPL" "-std=$standard" "$FIXTURES/quantified_witnesses.cpp" -o "$base.nested" --cppl-trust-report \
        "--cppl-emit-projection=$base.nested.ii" > "$base.nested.report"
    expect '^Laws proven: +7$' "$base.nested.report"
    expect '^Function contracts proven: +3$' "$base.nested.report"
    expect '^  partial correctness only: +0$' "$base.nested.report"
    expect '^Recursive call measures proven: +1$' "$base.nested.report"
    expect '^Call preconditions proven: +8$' "$base.nested.report"
    expect '^Loop invariants proven: +2$' "$base.nested.report"
    expect '^Loop measures proven: +1$' "$base.nested.report"
    expect '^Unresolved obligations: +0$' "$base.nested.report"
    expect '^Trust-dependent claims: +0$' "$base.nested.report"
    "$base.nested"
    if program=$(grep -v '^#' "$base.nested.ii") &&
        grep -Eq 'exists *\(|forall *\(|invariant *\(|decreases *\(|old *\(|__cppl_' <<< "$program"; then
        exit 1
    fi
    if "$CPPL" "-std=$standard" "$FIXTURES/negative/quantified_witnesses.cpp" -o "$base.invalid" \
        > "$base.invalid.log" 2>&1; then
        exit 1
    fi
    expect "law 'missing_base' is not proven" "$base.invalid.log"
    test ! -e "$base.invalid"
done

echo 'existentials are established by kernel-checked witnesses, opened without escaping, and erase completely'
