#!/usr/bin/env bash
# SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
#
# What a type or an attribute has the compiler believe of storage, that no other
# name reaches it or that it is aligned better than its type, no caller owes and
# nothing proves. It is refused on every declaration of a verified function and
# in its body, and left alone where it is true by itself.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/assumed-storage.XXXXXX")

accept assumed_storage

# asserts <qualifier or attribute> <name> <function>
asserts() {
    printf '%s' "$1 '$2' on verified function '$3' asserts a fact the compiler assumes and nothing proves;" \
        " remove the $1 (SPEC.md DECLCOVER-021)"
}
unproven=", and nothing proves the alignment the compiler assumes by it; name the type itself (SPEC.md"
unproven="$unproven DECLCOVER-021, DEFINEDBEHAVIOR-011)"
better="by 'Aligned', an alias aligned to 64 bytes where 'unsigned int' is aligned to 4$unproven"
aligned() {
    printf '%s' "verified function '$1' designates storage $better"
}
refuse assumed_storage/declarations \
    6:19 "$(asserts qualifier __restrict parameter)" 14:19 "$(asserts qualifier __restrict reference)" \
    23:19 "$(asserts qualifier __restrict by_an_alias)" 34:23 "$(asserts qualifier __restrict Cell::of_the_object)" \
    43:19 "$(asserts qualifier __restrict of_an_argument)" \
    57:19 "$(aligned pointee)" 64:19 "$(aligned referred)" 72:19 "$(aligned pointee_by_an_alias)" \
    81:19 "$(aligned referred_by_a_template)" 87:25 "$(aligned returned)" \
    95:19 "verified function 'value_by_an_alias' designates storage by 'Block', an alias with the attribute 'align_value'$unproven" \
    102:19 "$(asserts attribute align_value value)" 109:41 "$(asserts attribute leaf calls_back)" \
    115:15 "$(asserts attribute noescape escaping)"

restricted() {
    printf '%s' "it uses '$1', whose qualifier '__restrict' asserts that no other name reaches the object, which the" \
        " compiler assumes and nothing proves; remove the qualifier (SPEC.md DECLCOVER-021)"
}
refuse assumed_storage/bodies \
    14:19 "$(restricted p)" 22:19 "it designates storage at line 25 $better" \
    29:19 "it designates storage at line 33 $better" 36:15 "$(restricted own)" \
    42:19 "it designates storage at line 45 $better" 48:19 "it designates storage at line 51 $better"

echo "what a type has the compiler assume of storage is refused where nothing proves it: ok"
