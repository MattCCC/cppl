#!/usr/bin/env bash
# Written proofs that must be refused.
#
# A written proof is not a way to be believed. Every one of these fails, none
# produces a program, and each says precisely what was wrong and where.
set -euo pipefail

CPPL="$1"
# These fixtures exist only to be refused, so they live apart from the ones that
# must compile: nothing here is ever expected to produce a program.
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proofs.XXXXXX")

# Compiles a fixture that must fail, and leaves its output in "$run/<name>.log".
refuse() {
    local name="$1"
    local status=0
    "$CPPL" -std=c++17 "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -q "PROVEN" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        exit 1
    fi
    if ! grep -q "error" "$run/$name.log"; then
        echo "$name did not fail as an error" >&2
        exit 1
    fi
    # The failure points back at the developer's own source.
    grep -q "$name.cpp:" "$run/$name.log"
}

# SPEC: REFL-001
# refl where the two sides are not definitionally equal. Only the kernel can
# say so, and it is the kernel that says so.
refuse false_proof
grep -q "kernel-rejection" "$run/false_proof.log"
grep -q "add_one_changes_nothing_holds" "$run/false_proof.log"
grep -q "definitionally equal" "$run/false_proof.log"

# exact with evidence for another proposition, apply whose conclusion has the
# wrong shape, a proof name that was never declared, and a law that is named by
# a proof of one instance and by nothing that discharges the law itself.
refuse rejected_proofs
grep -q "does not prove what proof 'add_one_increments_by_exact' claims" \
    "$run/rejected_proofs.log"
grep -q "cannot be applied to what proof 'add_one_is_add_one_by_apply' claims" \
    "$run/rejected_proofs.log"
grep -q "no proof or assumed premise named 'no_such_proof' is in scope" \
    "$run/rejected_proofs.log"
grep -q "nothing establishes the law itself" "$run/rejected_proofs.log"

# Instantiation that does not hold up: not instantiated at all, the wrong type,
# more arguments than the evidence quantifies over, the wrong value, and one
# argument short.
refuse rejected_instantiations
grep -q "does not prove what proof 'at_41_uninstantiated_holds' claims" \
    "$run/rejected_instantiations.log"
grep -q "cannot be instantiated at a term of type 'i32'" "$run/rejected_instantiations.log"
grep -q "instantiated at more arguments than it quantifies over" \
    "$run/rejected_instantiations.log"
grep -q "does not prove what proof 'at_42_by_wrong_value_holds' claims" \
    "$run/rejected_instantiations.log"
grep -q "does not prove what proof 'at_seven_and_three_holds' claims" \
    "$run/rejected_instantiations.log"

# An instantiated conclusion of exactly the claim's shape that establishes a
# different equality. Only the kernel can tell, and it is the kernel that does.
grep -q "kernel-rejection" "$run/rejected_instantiations.log"
grep -q "instantiating that evidence establishes" "$run/rejected_instantiations.log"

# The argument a diagnostic blames is the one the author wrote: not the
# statement, not the declaration, but that term's own line and column.
source="$FIXTURES/rejected_instantiations.cpp"
line=$(grep -n "exact identity_general(41);" "$source" | cut -d: -f1)
column=$(awk -v n="$line" 'NR == n { print index($0, "(41)") + 1 }' "$source")
grep -q "rejected_instantiations.cpp:$line:$column:" "$run/rejected_instantiations.log"

# A law whose written proof was refused is never quietly closed by the
# compiler's own strategy instead.
if grep -q "identity_returns_input_again.*is not proven" "$run/rejected_proofs.log"; then
    echo "a law with a refused proof was re-attempted by the compiler" >&2
    exit 1
fi

# SPEC: PROOF-007
# apply whose conclusion has exactly the goal's shape but does not close it:
# nothing before the kernel can tell, and the kernel says which terms differ.
refuse unsound_apply
grep -q "kernel-rejection" "$run/unsound_apply.log"
grep -q "definitionally equal" "$run/unsound_apply.log"

# SPEC: PROOF-008, PROOF-010, PROOFSRC-002, EDGECASE-074, CORPUS-016
# Conditional laws that do not hold up. A premise is supposed, never granted:
# naming the wrong one, naming one where none is supposed, concluding something
# false underneath one, leaving one behind, and handing one evidence that does
# not establish it all fail, each where it was written.
refuse rejected_conditionals
grep -q "'h' does not name the premise this goal supposes" "$run/rejected_conditionals.log"
grep -q "'h' has no matching premise to stand for" "$run/rejected_conditionals.log"
grep -q "proof 'unguarded_holds' leaves a goal open" "$run/rejected_conditionals.log"
grep -q "has already closed every goal it states" "$run/rejected_conditionals.log"

# Supposing a premise does not establish the conclusion, and a premise handed to
# an application is evidence like any other. Only the kernel can say so.
grep -q "kernel-rejection" "$run/rejected_conditionals.log"
grep -q "proof 'false_under_a_premise_holds' does not establish law" \
    "$run/rejected_conditionals.log"
grep -q "proof 'taken_unguarded_holds' does not establish law" "$run/rejected_conditionals.log"

# The premise a conditional law supposes is part of the goal the kernel is
# given, so a trust report can never describe one of these as proven.
if grep -q "Laws proven: *[1-9]" "$run/rejected_conditionals.log"; then
    echo "a refused conditional law was counted as proven" >&2
    exit 1
fi

# SPEC: PROOF-011
# Rewrites that do not hold up. An equality that does not occur in the goal,
# evidence that is not an equality at all, a transformed goal that is still
# false, and a rewrite whose remaining goal nothing closes.
refuse rejected_rewrites
grep -q "which does not occur in the goal" "$run/rejected_rewrites.log"
grep -q "does not establish an equality" "$run/rejected_rewrites.log"
grep -q "proof 'nothing_closes_it_holds' leaves a goal open" "$run/rejected_rewrites.log"
grep -q "kernel-rejection" "$run/rejected_rewrites.log"
grep -q "proof 'false_after_rewriting_holds' does not establish law" \
    "$run/rejected_rewrites.log"

# A tactic this implementation does not have is refused, not ignored.
refuse unsupported_proof_body
grep -q "does not begin a proof statement" "$run/unsupported_proof_body.log"
# The note names every statement there is, so it never steers an author away
# from one that would have worked.
for statement in "'refl;'" "'exact <evidence>;'" "'apply <evidence>;'" "'rewrite <evidence>;'" \
    "'contradiction <evidence>;'" "'assume <name> : <proposition>;'" "'cases <subject> { ... }'" \
    "'decompose <subject> { ... }'" "'induction <subject>;'" "'induction <subject> { ... }'"; do
    grep -qF "$statement" "$run/unsupported_proof_body.log"
done
# A statement the proof grammar does not have is a syntax error.
grep -q "error \[cppl-syntax\]: 'simplify' does not begin a proof statement" "$run/unsupported_proof_body.log"

# Where it was written, not where the preprocessor's output has it.
refuse unsupported_statement_after_spaces
grep -q "unsupported_statement_after_spaces.cpp:7:16: error" "$run/unsupported_statement_after_spaces.log"

# A clause or a qualifier of a law on a proof is refused by name, each where it
# was written, and nothing of either declaration reaches Clang.
refuse proof_forms
grep -qF "proof_forms.cpp:3:5: error [cppl-syntax]: a proof declaration has no 'expects' clause" \
    "$run/proof_forms.log"
grep -qF "state the premise in the proposition, as in 'proves (P ==> Q)'" "$run/proof_forms.log"
grep -qF "proof_forms.cpp:10:1: error [cppl-syntax]: a proof is never trusted" "$run/proof_forms.log"
if grep -q "unknown type name\|error: expected" "$run/proof_forms.log"; then
    echo "a refused proof form reached Clang" >&2
    cat "$run/proof_forms.log" >&2
    exit 1
fi

# A proof concludes once and has no other clause, and a Law has premises and a
# conclusion. Each clause too many is one error where it stands, whatever stands
# around it, and a proof with a body is never told that it needs one.
refuse proof_clauses
while IFS='|' read -r place reason; do
    if ! grep -qF "proof_clauses.cpp:$place: error [cppl-syntax]: $reason" "$run/proof_clauses.log"; then
        echo "a clause too many was not refused at $place: $reason" >&2
        cat "$run/proof_clauses.log" >&2
        exit 1
    fi
done <<'REASONS'
5:5|use one 'proves' clause; combine conjoined predicates with '&&' (SPEC.md CONTRACT-003, CONTRACT-024)
12:5|a proof declaration has no 'decreases' clause
18:5|a proof declaration has no 'invariant' clause
26:5|a proof declaration has no 'ensures' clause
32:5|a Law has only 'expects' and 'proves' clauses
REASONS
if [ "$(grep -c ': error ' "$run/proof_clauses.log")" -ne 5 ]; then
    echo "a clause too many was refused for another reason too" >&2
    cat "$run/proof_clauses.log" >&2
    exit 1
fi

# SPEC: EDGECASE-083
# Circular evidence is not evidence.
refuse cyclic_proofs
grep -q "depends on itself" "$run/cyclic_proofs.log"

# A construct has at most one clause of each kind but 'expects' and 'ensures'
# (SPEC.md CONTRACT-003, CONTRACT-024). A repeated clause of another kind is
# refused where it was written rather than being silently conjoined,
# overwritten or dropped, and the diagnostic says what replaces it.
refuse repeated_clauses
if grep -q "use one 'expects' clause\|use one 'ensures' clause\|ensures clauses" "$run/repeated_clauses.log"; then
    echo "a repeated 'expects' or 'ensures' was refused" >&2
    exit 1
fi
grep -q "repeated_clauses.cpp:18:5: error.*use one 'proves' clause; combine conjoined predicates with '&&'" \
    "$run/repeated_clauses.log"
grep -q "repeated_clauses.cpp:24:5: error.*use one 'invariant' clause; combine conjoined predicates with '&&'" \
    "$run/repeated_clauses.log"
# Conjoined, two measures would be one Boolean, which is no measure.
grep -qF "repeated_clauses.cpp:33:5: error [cppl-syntax]: use one 'decreases' clause; list the components of a lexicographic measure in it, as in 'decreases (outer, inner)' (SPEC.md CONTRACT-003, TERMINATION-004)" \
    "$run/repeated_clauses.log"
grep -q "use one 'invariant' clause; combine conjoined predicates with '&&'" \
    "$run/repeated_clauses.log"

# Every 'expects' precedes 'invariant', and the diagnostic names the order.
grep -q "repeated_clauses.cpp:41:5: error.*'expects' must precede 'invariant' (the order is every 'expects', then 'invariant', then every 'ensures' or the 'proves', then 'decreases')" \
    "$run/repeated_clauses.log"

# 'expects' states what the caller owes, so it precedes the conclusion clause.
grep -q "repeated_clauses.cpp:52:5: error.*'expects' must precede the conclusion clause" "$run/repeated_clauses.log"
grep -q "'expects' must precede the conclusion clause" "$run/repeated_clauses.log"

# A measure list is lexicographic, so a second 'decreases' is refused too: the
# parts of one measure are separated by ',', never conjoined across clauses.
grep -q "a loop states one 'decreases' clause" "$run/repeated_clauses.log"
grep -q "a lexicographic measure is one clause with its parts separated by ','" \
    "$run/repeated_clauses.log"

echo "written proofs fail closed: false, mismatched, mis-instantiated, unknown," \
     "unsupported, circular and repeated-clause"
