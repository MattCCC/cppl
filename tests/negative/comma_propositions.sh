#!/usr/bin/env bash
# SPEC: SPECEXPR-009, EXPR-020, SPECEXPR-002, SCHEMA-015
#
# A proposition is not a comma expression. `P, Q` shows two propositions and is
# the C++ value of `Q` alone, so a clause of it used to state less than its text:
# a Law was proven and a contract kept whose left operand is false. Every place
# that takes one proposition refuses it at the comma, in one pair of parentheses
# and in more: each clause of a function, a member, a constructor, a template and
# a Law, the predicate of a refinement, the invariant of a loop, the body of a
# quantifier, and what a proof assumes or binds.
#
# An operand of a larger expression stays the C++ expression it is, and a comma
# that separates arguments, binders, the components of a measure or the premises
# of a mathematical Law, or that the program overloads, is no such operator:
# `comma_separators.cpp` is accepted.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/comma-propositions.XXXXXX")

proposition="this proposition is a comma expression, which states its right operand alone; write 'P && Q', or a clause for each where the clause may be repeated (SPEC.md SPECEXPR-009)"
operand="the comma operator inside an expression is not modeled; write its operands as statements of their own (SPEC.md EXPR-020)"

# refuse <reason> <name> <place>...: the fixture is refused in the first and the
# last standard with an error for the reason at each place and nowhere else, and
# produces no program.
refuse() {
    local reason="$1" name="$2" standard status place log
    shift 2
    for standard in c++17 c++26; do
        status=0
        log="$run/$name-$standard.log"
        "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/comma_propositions/$name.cpp" -o "$run/$name" \
            > "$log" 2>&1 || status=$?
        if [ "$status" -ne 1 ] || [ -e "$run/$name" ]; then
            echo "$name was not refused in $standard: status $status" >&2
            cat "$log" >&2
            exit 1
        fi
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            echo "$name was described as proven in $standard" >&2
            cat "$log" >&2
            exit 1
        fi
        for place in "$@"; do
            if ! grep -F "$name.cpp:$place: error [unsupported-semantics]: " "$log" | { grep -qF -- "$reason" && cat > /dev/null; }; then
                echo "$name was not refused at $place in $standard: $reason" >&2
                cat "$log" >&2
                exit 1
            fi
        done
        if [ "$(grep -c ': error \[' "$log")" -ne "$#" ]; then
            echo "$name reported other errors than the $# stated in $standard" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}

# Each place is that of the comma, the last one of several.
refuse "$proposition" expects 6:19 13:20 20:26
refuse "$proposition" ensures 11:25 17:26 23:20 29:27 37:22 43:21
refuse "$proposition" function_invariant 6:21 13:22
refuse "$proposition" loop_invariant 10:27 23:28 36:59
refuse "$proposition" law_expects 8:19 12:20 16:25 20:16
refuse "$proposition" proves 6:18 9:19 12:18 18:19 25:23 29:24
refuse "$proposition" refinement 5:34 6:38 7:48
refuse "$proposition" quantifier_body 8:36 11:36 14:46 17:53 20:37 23:40
refuse "$proposition" proof_statements 8:22 16:23 23:19 32:20
refuse "$proposition" members_and_templates 11:27 17:39 23:30 32:28 42:39 50:34

# Beside a connective, and beneath a `!` the author wrote, it is an operand.
refuse "$operand" connective_operand 6:14 9:42 12:32

for standard in c++17 c++20 c++23 c++26; do
    twin="$run/separators-$standard"
    if ! "$CPPL" "-std=$standard" "$FIXTURES/comma_separators.cpp" --cppl-emit-evidence="$twin.evidence" -o "$twin" \
        > "$twin.log" 2>&1; then
        echo "commas that are no proposition's operator were refused in $standard" >&2
        cat "$twin.log" >&2
        exit 1
    fi
    "$RECHECK" "$twin.evidence" > "$twin.recheck" 2>&1 || {
        cat "$twin.recheck" >&2
        exit 1
    }
    "$twin"
done
echo 'no proposition stated the right operand of a comma alone'
