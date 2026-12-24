#!/usr/bin/env bash
# SPEC: SCHEMA-029 SCHEMA-073 SCHEMA-074
# An equation of function values, sizes, reads or chosen values that a premise
# states under a condition is proven from that premise. Congruence, which asks
# for equal arguments, stands beside it. A fact that is the goal closes it.
# The false claims next to them stay refused.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/stated-equations.XXXXXXXX")

# Every claim is proven, none assumed, and the evidence is the same under each
# language standard.
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$fixtures/math_stated_equations.cpp" --cppl-emit-evidence="$work/$std.ev"
    "$recheck" "$work/$std.ev" > "$work/$std.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$work/$std.report"
done
cmp "$work/c++17.ev" "$work/c++20.ev"
cmp "$work/c++20.ev" "$work/c++23.ev"

# SCHEMA-074. A fact that the automation does not prove of itself (its
# existential stands below a quantifier) closes the goal by the reader's
# `assumption`, without a step before it. The same Law has no other proof.
evidence=$work/c++20.ev
[ "$(grep -Ec ' \(assumption 0\)\) [0-9]+:typed:' "$evidence")" = 1 ]
awk '/^law cited_witness/ { print; getline; print; getline; print $0 ";"; exit }' \
    "$fixtures/math_stated_equations.cpp" > "$work/uncited.cpp"
if "$cppl" -std=c++20 -fsyntax-only "$work/uncited.cpp" 2> "$work/uncited.err"; then
    echo "the automation proves the cited fact: choose another" >&2
    exit 1
fi
grep -Fq "error [kernel-rejection]: law 'cited_witness' is not proven" "$work/uncited.err"

# refuse NAME CATEGORY REASON: the false claim NAME is refused for that reason,
# under every standard, with that one error, and writes no evidence.
refuse() {
    local name=$1 std
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_stated_equations/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "error [$2]: mathematical declaration '$name': $3" "$work/$name.err" ||
            { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c 'error' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}
unproven() { refuse "$1" kernel-rejection 'typed Law is not proven'; }

# The equation gives no equal arguments, sequences, indices or arms, and
# nothing about another function or field.
unproven false_arguments
unproven false_sequences
unproven false_indices
unproven false_choice
unproven false_function
unproven false_field
# Its condition, its case or its side of an equivalence is not established,
# or it is itself the condition, of a premise or of another conjunct.
unproven false_condition
unproven false_case
unproven false_converse
unproven false_antecedent
unproven false_beside
unproven false_strengthened
# A fact closes only the goal that it states.
refuse false_citation cppl-syntax 'the evidence states another proposition than the goal'
