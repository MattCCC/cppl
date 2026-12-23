#!/usr/bin/env bash
# SPEC: SCHEMA-097 SCHEMA-068 SCHEMA-070
# A claim that the automation does not prove as it stands is proven over a
# selection of its facts: the facts that the scalar representation states,
# a universally quantified fact as it stands or by its instances at the
# variables in scope and at zero. Arithmetic beside a quantified fact about
# an abstract predicate and the step of an induction over a recurrence are
# proven so. The claim over the selection, each instance and the use of that
# claim are claims of the unit, which `cppl-recheck` checks again; a false
# claim beside the same facts stays refused by the reason of its first
# reading.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/selected-facts.XXXXXXXX")

# Every claim of the fixture is proven, none assumed, and the evidence is
# the same under each language standard.
accepted=$fixtures/math_selected_facts.cpp
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$accepted" --cppl-emit-evidence="$work/accepted.$std.ev"
    "$recheck" "$work/accepted.$std.ev" > "$work/accepted.$std.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$work/accepted.$std.report"
done
cmp "$work/accepted.c++17.ev" "$work/accepted.c++20.ev"
cmp "$work/accepted.c++20.ev" "$work/accepted.c++23.ev"

# The claims are those the rule names. An instance of a quantified fact
# (SCHEMA-091) stands at a variable in scope, at zero of `@N` and of `@Z`, and
# for a fact over two binders at a term for each.
evidence=$work/accepted.c++20.ev
grep -Fq '(instance 1 (ref 2))' "$evidence"
grep -Fq '(instance 1 (nat_lit 0))' "$evidence"
grep -Fq '(instance 0 (int_lit 0))' "$evidence"
grep -Fq '(instance 1 (ref 3) (ref 1))' "$evidence"
grep -Fq '(instance 1 (nat_lit 0) (ref 1))' "$evidence"
# The claim over the selection is used at every binder of the sequent
# (SCHEMA-067), the five of `beside_any` with its type parameter among them.
grep -Eq '\(forall_elim [0-9]+ \(d[0-9a-f]+ 0\) \(ref 0\) \(ref 1\) \(ref 2\) \(ref 3\) \(ref 4\)\)' "$evidence"

# refuse NAME: the unit is refused at its declaration NAME by the reason of
# its first reading, with that one error, and writes no evidence.
refuse() {
    local name=$1
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_selected_facts/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "error [kernel-rejection]: mathematical declaration '$name': typed Law is not proven (expected a scalar proposition under observation)" \
            "$work/$name.err" || { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c 'error' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}

# A false claim stays refused beside the facts that a true one is proven
# beside: arithmetic that does not follow, as the statement of a Law, over a
# type parameter, under a binder of the goal, about a read that the
# antecedent of the goal guards, of an existential, of a match and as the
# claim of a binding; a step of an induction that the recurrence does not
# give; instances that add up to less than the claim; a quantified fact used
# against its direction; and a claim that only a fact left out could decide.
refuse false_beside
refuse false_any
refuse false_bound
refuse false_guarded
refuse false_witness
refuse false_cases
refuse false_binding
refuse false_step
refuse false_two_steps
refuse false_ordered
refuse unselected_fact

# What the selection does not reach is refused as before: a goal about the
# predicate that needs a scalar step first, and a fact needed at a term that
# is neither a variable nor zero.
refuse predicate_goal
refuse outside_instances
