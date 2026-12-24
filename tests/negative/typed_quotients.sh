#!/usr/bin/env bash
# SPEC: SCHEMA-031 SCHEMA-040 SCHEMA-074 SCHEMA-075 SCHEMA-077 SCHEMA-078 SCHEMA-085 SCHEMA-086 SCHEMA-087 SCHEMA-096
# What an earlier Law does not prove about a quotient or a lift, which names
# the claims of a declaration take, where no quantifier binds a quotient
# value, what a Law does not observe of one or build from one, what a binding
# about quotient values does not prove, and that no binding has the type of a
# quotient. A Law proves a claim only with exactly its parameters, premises and
# conclusion, in this order, and only from before the declaration; a claim that
# rests on an unproven Law is not proven. Each refusal of an unproven claim
# describes the Law that would prove it. The accepted twins are the units of
# `e2e/typed_quotients.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/typed-quotients.XXXXXX")

# refuse NAME COUNT DIAGNOSTIC...: the program is refused with COUNT errors,
# among them each DIAGNOSTIC, and leaves no evidence.
refuse() {
    local name="$1" count="$2" diagnostic
    shift 2
    if "$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/$name.cpp" --cppl-emit-evidence="$run/$name.ev" \
        > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    if [ -e "$run/$name.ev" ]; then
        echo "evidence was written for $name" >&2
        exit 1
    fi
    if [ "$(grep -c ': error \[' "$run/$name.log")" -ne "$count" ]; then
        echo "$name was not refused by $count errors" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

transitive="the claim is that the relation R of 'Fraction' is transitive: for carrier values x, y and z, R(x, y) and then R(y, z) give R(x, z)"
wanted="a Law before 'Fraction' with exactly these parameters, premises and conclusion would prove it, and may have a written proof (SCHEMA-096)"

# SCHEMA-096. Almost the statement of the claim: the premises or the
# parameters in another order, or one premise more.
for case in typed_quotient_premise_order:28 typed_quotient_parameter_order:28 typed_quotient_further_premise:27 \
    typed_quotient_later_law:19; do
    name=${case%:*}
    at="$name.cpp:${case#*:}:1:"
    refuse "$name" 1 \
        "$at error [kernel-rejection]: law 'FractionTransitive' is not proven" \
        "$at note: $transitive" \
        "$at note: $wanted"
done

# SCHEMA-087, SCHEMA-096. Each parameter of a lift has its own claim, and the
# refusal names the parameter.
refuse typed_quotient_unproven_lift 2 \
    "typed_quotient_unproven_lift.cpp:30:1: error [kernel-rejection]: law 'plusIndependent' is not proven" \
    "the claim is that 'plus' respects the relation of its parameter 'a': over the carriers, for the parameters of 'plus' and then one more value x of the type of 'a', if 'a' and x are related, the results are related" \
    "typed_quotient_unproven_lift.cpp:30:1: error [kernel-rejection]: law 'plusIndependent2' is not proven" \
    "the claim is that 'plus' respects the relation of its parameter 'b': over the carriers, for the parameters of 'plus' and then one more value x of the type of 'b', if 'b' and x are related, the results are related" \
    "a Law before 'plus' with exactly these parameters, premises and conclusion would prove it, and may have a written proof (SCHEMA-096)"

# SCHEMA-086. A claim without a scalar reading is refused with the same words.
refuse typed_quotient_structural_claim 1 \
    "typed_quotient_structural_claim.cpp:7:1: error [kernel-rejection]: mathematical declaration 'Somewhere': typed Law is not proven for 'SomewhereTransitive': the claim is that the relation R of 'Somewhere' is transitive: for carrier values x, y and z, R(x, y) and then R(y, z) give R(x, z); a Law before 'Somewhere' with exactly these parameters, premises and conclusion would prove it, and may have a written proof (SCHEMA-096)"

# SCHEMA-031, SCHEMA-086. A quantifier binds a value of a quotient only over an
# ordinary carrier, and only in the statement of a Law.
refuse typed_quotient_quantified_pair 1 \
    "typed_quotient_quantified_pair.cpp:7:5: error [cppl-syntax]: mathematical declaration 'among': a quantifier binds an ordinary value; a pair, a subtype, a function and a quotient over one of them are bound only by a parameter (SCHEMA-031) at 'among'"
refuse typed_quotient_quantified_definition 1 \
    "typed_quotient_quantified_definition.cpp:6:1: error [cppl-syntax]: mathematical declaration 'alone': a quotient type is admitted only as the type of a Law or lift parameter, of a variable quantified in a Law's statement and of a definition result (SCHEMA-086) at 'aloneIndependent'"

# SCHEMA-086. A Law calls no value of a quotient, matches on none, takes none from
# a match or a function, and names none in the type of a binder.
for case in typed_quotient_called:7 typed_quotient_matched:9 typed_quotient_selected:9 typed_quotient_repeated:8; do
    name=${case%:*}
    law=${name#typed_quotient_}
    refuse "$name" 1 \
        "$name.cpp:${case#*:}:5: error [cppl-syntax]: mathematical declaration '$law': a value of a quotient is observed only by its lifts and by equality (SCHEMA-086) at '$law'"
done
for case in typed_quotient_indexed:7 typed_quotient_measured:6 typed_quotient_restricted:7; do
    name=${case%:*}
    law=${name#typed_quotient_}
    refuse "$name" 1 \
        "$name.cpp:${case#*:}:5: error [cppl-syntax]: mathematical declaration '$law': the type of a binder names no value of a quotient (SCHEMA-086) at '$law'"
done

# SCHEMA-085, SCHEMA-086, SCHEMA-087. The statement of a Law builds no
# collection from a quotient parameter, a relation builds none from the result
# of a lift, and a lift that returns what it builds respects no relation that
# only counts the elements.
built="'concat' builds no collection from a value of a quotient, which is observed only by its lifts and by equality (SCHEMA-086)"
refuse typed_quotient_constructed 1 \
    "typed_quotient_constructed.cpp:8:5: error [cppl-syntax]: mathematical declaration 'constructed': $built at 'a'"
refuse typed_quotient_related 1 \
    "typed_quotient_related.cpp:7:1: error [cppl-syntax]: mathematical declaration 'Thrice': $built at 'doubled'"
refuse typed_quotient_doubled 2 \
    "typed_quotient_doubled.cpp:6:1: error [kernel-rejection]: law 'doubledIndependent' is not proven" \
    "typed_quotient_doubled.cpp:8:5: error [kernel-rejection]: law 'leaked' is not proven"

# SCHEMA-078, SCHEMA-086. The type of a binding is no quotient and names none.
for name in typed_quotient_declared typed_quotient_declared_inside; do
    refuse "$name" 1 \
        "$name.cpp:12:5: error [cppl-syntax]: mathematical declaration 'declared': a 'let' is of no quotient type, and 'Length' is a quotient: a quotient type is admitted only as the type of a Law or lift parameter, of a variable quantified in a Law's statement and of a definition result (SCHEMA-086); declare the term of the carrier type at 'Length'"
done

# SCHEMA-073, SCHEMA-096. The Law with the statement of the claim is false.
refuse typed_quotient_unproven_law 1 \
    "typed_quotient_unproven_law.cpp:7:5: error [kernel-rejection]: law 'sameNumerator' is not proven"

# SCHEMA-074, SCHEMA-075, SCHEMA-077, SCHEMA-086. What a binding without a
# proposition states over the carriers is evidence for itself and for nothing
# else, and beside it a written proposition observes a quotient value only by a
# lift or by equality.
refuse typed_quotient_binding_goal 1 \
    "typed_quotient_binding_goal.cpp:11:5: error [cppl-syntax]: mathematical declaration 'wrong': the evidence states another proposition than the goal"
refuse typed_quotient_binding_open 1 \
    "typed_quotient_binding_open.cpp:8:5: error [kernel-rejection]: mathematical declaration 'wrong': typed Law is not proven for the goal that the body leaves open"
refuse typed_quotient_binding_observed 1 \
    "typed_quotient_binding_observed.cpp:12:5: error [cppl-syntax]: mathematical declaration 'observed': a value of a quotient is observed only by its lifts and by equality (SCHEMA-086) at 'observed'"
refuse typed_quotient_binding_compared 1 \
    "typed_quotient_binding_compared.cpp:12:5: error [cppl-syntax]: mathematical declaration 'compared': an equality at a quotient compares two values of that quotient (SCHEMA-086) at 'compared'"
refuse typed_quotient_binding_term 1 \
    "typed_quotient_binding_term.cpp:12:5: error [cppl-syntax]: mathematical declaration 'wrong': the evidence states another proposition than the goal"
refuse typed_quotient_binding_bound 1 \
    "typed_quotient_binding_bound.cpp:16:5: error [cppl-syntax]: mathematical declaration 'wrong': missing or mismatched index proof"

# SCHEMA-040. The names of the claims are taken by the declaration.
refuse typed_quotient_claim_name 1 \
    "typed_quotient_claim_name.cpp:28:1: error [cppl-syntax]: mathematical declaration 'Fraction': an earlier Law has the name of a claim that 'Fraction' states (SCHEMA-040) at 'FractionTransitive'"
refuse typed_quotient_ordinary_claim_name 1 \
    "typed_quotient_ordinary_claim_name.cpp:8:5: error [cppl-syntax]: mathematical declaration 'plusIndependent2': a quotient, definition or lift of the unit states a claim under this name (SCHEMA-040)"
refuse scalar_quotient_ordinary_claim_name 1 \
    "scalar_quotient_ordinary_claim_name.cpp:8:5: error [cppl-syntax]: mathematical declaration 'residueIndependent': a quotient, definition or lift of the unit states a claim under this name (SCHEMA-040)"

# SCHEMA-018, SCHEMA-087. The names are taken from definitions too, for each
# quotient parameter of a lift and for a definition over a quotient.
refuse typed_quotient_definition_claim_name 1 \
    "typed_quotient_definition_claim_name.cpp:7:1: error [cppl-syntax]: mathematical declaration 'twiceIndependent': duplicate declaration at 'twiceIndependent'"
refuse typed_quotient_second_claim_name 1 \
    "typed_quotient_second_claim_name.cpp:7:1: error [cppl-syntax]: mathematical declaration 'plusIndependent2': duplicate declaration at 'plusIndependent2'"
