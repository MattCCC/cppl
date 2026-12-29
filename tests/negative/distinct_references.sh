#!/usr/bin/env bash
# SPEC: STORAGE-012, STORAGE-002, CONSTRUCT-022, TUBOUND-004
# RFC 0073; AGENTS.md 11, 16, 23
#
# What a precondition stating two parameters to be different objects does not
# grant.
#
# The body of a function that states `&a != &b` keeps the two apart, so a call
# that hands it one object would make its contract false of what runs. Each
# call below is owed the precondition and is refused where the calling body
# does not show the two arguments to be different objects: one object twice, a
# local and a reference bound to it, two references nothing states apart, two
# elements at unknown indices, and what a call shows nothing of: a temporary,
# a default argument, and anything but two named locals where the callee
# writes nothing. The
# forms the comparison is not read in stay refused as the address they take
# (CONSTRUCT-022), so none of them is supposed by a body without being owed by
# a call.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/distinct-references.XXXXXX")
cases_begin "$run/cases"

# refuse <fixture> <diagnostic> [option...]: refused with that diagnostic, with
# nothing proven wrong reported as proven and no object written.
refuse() {
    local name="$1" message="$2"
    shift 2
    local status=0
    "$CPPL" -std=c++20 -c "$FIXTURES/negative/$name.cpp" -o "$run/$name.o" "$@" > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        exit 1
    fi
    if [ "$status" -ne 1 ] || [ -e "$run/$name.o" ]; then
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -Fq "$message" "$run/$name.log"; then
        echo "$name was not refused because: $message" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# A call that does not show its two arguments to be different objects.
owed() {
    echo "error [kernel-rejection]: call-site precondition for '$1 -> $2' is not proven"
}
case_run refuse distinct_references_same_object "$(owed same_object keep_second)"
case_run refuse distinct_references_two_references "$(owed two_references keep_second)"
case_run refuse distinct_references_other_pair "$(owed other_pair keep_second)"
case_run refuse distinct_references_local_alias "$(owed local_alias keep_second)"
case_run refuse distinct_references_member "$(owed Counter::with keep_second)"
case_run refuse distinct_references_elements "$(owed elements keep_second)"
case_run refuse distinct_references_read_only "$(owed read_only first_of)"
case_run refuse distinct_references_temporary "$(owed temporary first_of)"
case_run refuse distinct_references_default_argument \
    "verified function 'default_argument' cannot be stated to the formal core: call argument count differs from \
the contract"

# A body keeps apart only the pair its precondition states.
case_run refuse distinct_references_missing_pair \
    "error [kernel-rejection]: return path 'keep_last path 1' does not satisfy its contract"

# Two declarations of one function state the same objects apart, or different
# contracts.
case_run refuse distinct_references_redeclared "error [elaboration]: the postcondition of verified function \
'keep_second' was not stated over the parameters of verified function 'keep_second'"

# The forms the comparison is not read in: each is the address it takes.
address() {
    echo "the $1 of verified function '$2' is not modeled by this implementation: operator '&' is not modeled \
(SPEC.md CONSTRUCT-022)"
}
for form in negated equal disjunct conditional implication by_value record array rvalue ordered itself; do
    case_run refuse "distinct_references_form_$form" "$(address precondition "$form")"
done
case_run refuse distinct_references_form_postcondition "$(address postcondition postcondition)"
case_run refuse distinct_references_form_member_function "$(address precondition Holder::member_function)"
case_run refuse distinct_references_form_template "$(address precondition templated)"
case_run refuse distinct_references_form_in_body "verified function 'in_body' has a body this implementation \
cannot state as a value: operator '&' is not modeled (SPEC.md CONSTRUCT-022)"

# Across units the statement an interface records includes what the contract
# states apart: a call owes it, and a declaration without it is another
# contract.
units() {
    local from="$FIXTURES/distinct_references_units"
    "$CPPL" -std=c++20 -c "$from/keep.cpp" -o "$run/keep.o" "--cppl-emit-interface=$run/keep.cppli" \
        > "$run/keep.log" 2>&1
    local interface="--cppl-import-interface=$run/keep.cppli"
    refuse distinct_references_unit_same "$(owed same_object keep_second)" "-I$from" "$interface"
    refuse distinct_references_unit_unstated "error [verification-interface]: the contract this translation unit \
declares for 'keep_second' is not the one" "$interface"
}
case_run units
cases_end
echo "no call was accepted that does not show the objects its callee states apart"
