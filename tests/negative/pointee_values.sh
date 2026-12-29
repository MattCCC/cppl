#!/usr/bin/env bash
# SPEC: STORAGE-013, CONTRACT-024, VERIFIED-037, TUBOUND-004
# RFC 0074; AGENTS.md 11, 16, 23
#
# What a contract does not get to say of the object a pointer parameter
# designates.
#
# A clause reads `*p` as the value of one object the function is handed, which
# the body holds as a place and a call hands and takes back. Each false claim
# below is refused by proof: what a write through another pointer may have
# changed, what a path did not write, what a call's precondition is owed and
# what its postcondition does not say. Each form the object is not read in
# stays refused as the dereference it is, so no clause supposes a value nothing
# hands it.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/pointee-values.XXXXXX")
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

# A claim the body or a call does not establish.
unproven() {
    echo "error [kernel-rejection]: return path '$1 path ${2:-1}' does not satisfy its contract"
}
case_run refuse pointee_values_other_write "$(unproven other_write)"
case_run refuse pointee_values_raised_by_two "$(unproven raised_by_two)"
case_run refuse pointee_values_unwritten "$(unproven unwritten 2)"
case_run refuse pointee_values_const_changed "$(unproven const_changed)"
case_run refuse pointee_values_call_after "$(unproven call_after)"
case_run refuse pointee_values_call_alias "$(unproven call_alias)"
case_run refuse pointee_values_call_written_before "$(unproven call_written_before)"
case_run refuse pointee_values_call_unshown \
    "error [kernel-rejection]: call-site precondition for 'call_unshown -> small' is not proven"

# The forms the object is not read in: each is the dereference it is.
unread() {
    echo "the $1 of verified function '$2' is not modeled by this implementation: reading 'p' requires \
'readable(p)', which was not established"
}
for form in no_capability nullable sized member element enumerated refined old_unreadable; do
    case_run refuse "pointee_values_$form" "$(unread postcondition "$form")"
done
case_run refuse pointee_values_premise_unreadable "$(unread precondition premise_unreadable)"
case_run refuse pointee_values_premise_first "$(unread precondition premise_first)"
case_run refuse pointee_values_member_function "$(unread postcondition Reader::member_function)"
case_run refuse pointee_values_template "$(unread postcondition templated)"
case_run refuse pointee_values_same_clause "the precondition of verified function 'same_clause' is not modeled by \
this implementation: dereferencing a pointer requires the memory-validity obligations of RFC 0014"
case_run refuse pointee_values_indirect "the postcondition of verified function 'indirect' is not modeled by this \
implementation: dereferencing this expression requires a pointer whose storage this implementation can identify"

# A call hands the object only as a pointer parameter of the calling function.
case_run refuse pointee_values_call_local "local 'local' has type 'const unsigned int *', which is not modeled"
case_run refuse pointee_values_clause_call "the contract of 'value_of' speaks of '*p', and this call hands it a \
pointer that is no pointer parameter of the calling function, whose object is not followed (SPEC.md STORAGE-013)"

# Across units the statement an interface records includes what the contract
# says of the object: a call owes it, and a declaration without it is another
# contract.
units() {
    local from="$FIXTURES/pointee_values_units"
    local interface="--cppl-import-interface=$run/keep.cppli"
    "$CPPL" -std=c++20 -c "$from/keep.cpp" -o "$run/keep.o" "--cppl-emit-interface=$run/keep.cppli" \
        > "$run/keep.log" 2>&1
    refuse pointee_values_unit_unshown \
        "error [kernel-rejection]: call-site precondition for 'unit_unshown -> small' is not proven" "-I$from" \
        "$interface"
    refuse pointee_values_unit_unstated "error [verification-interface]: the contract this translation unit \
declares for 'small' is not the one" "$interface"
}
case_run units
cases_end
echo "no contract said of an object what its body, its callers or its form do not give it"
