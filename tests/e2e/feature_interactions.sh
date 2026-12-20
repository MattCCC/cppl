#!/usr/bin/env bash
# SPEC: EXISTS-002, EXISTS-003, EXISTS-005, DEFINEDBEHAVIOR-004, ARITH-008, PROOF-012, ERASE-003
#
# `fixtures/feature_interactions.cpp` uses the features of 1.1.0 together: an
# existential precondition bounding a shift's count and excluding a path that
# throws, the call that owes it, a scoped enumeration read and shifted, and
# existential evidence named by a proof `let`. In every language mode each
# claim is proven assumption-free, the program prints what it computes, and no
# quantifier, clause or proof reaches the runtime program.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/feature-interactions.XXXXXX")

expect() {
    local pattern="$1" report="$2"
    if ! grep -Eq "$pattern" "$report"; then
        echo "the report does not state: $pattern" >&2
        cat "$report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    base="$run/feature-interactions-$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/feature_interactions.cpp" -o "$base" --cppl-trust-report \
        "--cppl-emit-projection=$base.runtime.ii" > "$base.report"

    # Four contracts, the call's existential precondition and the two proofs.
    # Before C++20 the promoted enumeration's right shift is a signed shift that
    # owes a nonnegative operand, one more operation shown defined.
    expect '^Function contracts proven: +4$' "$base.report"
    expect '^  assumption-free: +4$' "$base.report"
    expect '^Call preconditions proven: +1$' "$base.report"
    expect '^Proof declarations proven: +2$' "$base.report"
    if [ "$standard" = c++17 ]; then
        expect '^Defined operations proven: +4$' "$base.report"
    else
        expect '^Defined operations proven: +3$' "$base.report"
    fi
    expect '^Unresolved obligations: +0$' "$base.report"
    expect '^Trust-dependent claims: +0$' "$base.report"
    expect '^Assumption-free claims: +6$' "$base.report"
    expect '^Partial-correctness contracts: +0$' "$base.report"

    output=$("$base")
    if [ "$output" != "7 21 16 12" ]; then
        echo "expected the verified program to print '7 21 16 12', got '$output' ($standard)" >&2
        exit 1
    fi

    # Neither proof declaration, nor a quantifier or clause, is left; line
    # markers name source files, whose paths may contain any word.
    if program=$(grep -v '^# [0-9]' "$base.runtime.ii") &&
        grep -Eq '(^|[^_[:alnum:]])(exists *\(|expects *\(|ensures *\(|proves *\(|kept|__cppl_)' <<< "$program"; then
        echo "a quantifier, clause or proof survived into the erased translation unit ($standard)" >&2
        exit 1
    fi
done

echo 'the features of 1.1.0 verify together in every mode and erase completely'
