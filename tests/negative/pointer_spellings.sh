#!/usr/bin/env bash
# SPEC: VERIFIED-036, VERIFIED-038, REFINE-004, REFINE-010, REFINE-064,
# STDMODEL-020
#
# What a pointer or a reference designates does not depend on how its type is
# spelled: by an alias, a typedef, an alias template, a template parameter or
# `decltype`. A write owes the predicates of what the spelling names, a pointer
# to arrays is no pointer to elements, and a spelling that cannot be followed to
# the refinement it may name is refused.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/pointer-spellings.XXXXXX")

accept pointer_spellings

unshown() {
    printf '%s' "this value is not shown to satisfy refinement type '$1'"
}
refuse pointer_spellings/broken_refinements \
    44:14 "$(unshown Small)" 51:5 "$(unshown Ordered)" 58:5 "$(unshown Ordered)" 65:20 "$(unshown Small)" \
    72:14 "$(unshown Small)" 79:5 "$(unshown Ordered)" 85:13 "$(unshown Small)" 86:2 "$(unshown Small)" \
    91:5 "$(unshown Ordered)" 98:17 "$(unshown Small)" 105:17 "$(unshown Small)" 112:17 "$(unshown Small)"

several="subscripting 'p' selects one of several arrays, which is not modeled"
refuse pointer_spellings/several_arrays \
    14:19 "'written_out' has a body this implementation cannot state as a value: $several" \
    23:19 "'by_alias' has a body this implementation cannot state as a value: $several" \
    32:19 "'by_alias_template' has a body this implementation cannot state as a value: $several" \
    42:19 "'by_parameter' has a body this implementation cannot state as a value: $several" \
    53:19 "'by_decltype' has a body this implementation cannot state as a value: $several"

unfollowed() {
    printf '%s' "a type written as '$1', which may name a refinement through a spelling this implementation does not follow"
}
refuse pointer_spellings/unfollowed \
    23:15 "the pointee of 'pair' has $(unfollowed Pair)" 30:15 "the pointee of 'pair' has $(unfollowed Ordered)" \
    37:19 "$(unfollowed Pair)" 44:19 "$(unfollowed "Indirect<unsigned int>")"
computed="decltype(static_cast<m::Pair *>(nullptr))"
refuse pointer_spellings/unfollowed_signatures \
    15:31 "$(unfollowed Pair)" 16 "$(unfollowed Pair)" 21:15 "$(unfollowed Pair)" 22 "$(unfollowed Pair)" \
    28:65 "$(unfollowed "$computed")" 29 "$(unfollowed "$computed")" 29 "$(unfollowed "$computed")" \
    30 "$(unfollowed "$computed")"

# A parameter written as an array is a pointer to storage of the caller's, which
# neither the function nor a clause of its contract may name.
accept array_parameters
written() {
    printf '%s' "'$1' has a parameter of type 'unsigned int$2', which is not modeled"
}
refuse array_parameters \
    7:19 "$(written claims '[4]')" 15:19 "$(written by_alias '[4]')" 22:19 "$(written of_unknown_extent '[]')" \
    28:19 "$(written of_several_arrays '[2][3]')" 37:14 "$(written Holder::Holder '[4]')" \
    46:23 "$(written Holder::member '[4]')" 55:12 "$(written by_template '[4]')" 65:15 "$(written head '[2]')" \
    72:19 "$(written ensured '[4]')" 79:19 "$(written expected '[4]')" 87:19 "$(written ensured_apart '[4]')" \
    95:19 "$(written ensured_on_a_premise '[4]')" 102:19 "$(written measured '[4]')" \
    110:12 "$(written ensured_by_template '[4]')" 123:14 "$(written Copied::Copied '[4]')" \
    134:19 "'indexed' has a parameter of type 'const unsigned int[4]', which is not modeled" \
    140:15 "'indexing' has a parameter of type 'const unsigned int[4]', which is not modeled"
grep -qF "note: a parameter written as an array is a pointer to storage of the caller's, which other names may \
designate (C++ [dcl.fct]); write the pointer, and state the capability to reach what it designates in an 'expects' \
clause (SPEC.md VERIFIED-036, VERIFIED-038)" "$run/array_parameters-c++17.log"

echo 'what a pointer or a reference designates does not depend on how its type is spelled'
