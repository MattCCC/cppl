#!/usr/bin/env bash
# SPEC: CXXTYPE-001, EXPR-006, SPECEXPR-001, REFINE-042, VERIFIED-038
#
# What a read of volatile storage yields may change by means no statement of the
# program shows (SPEC.md E.21), so no verified body and no clause reads any,
# whether the qualifier stands on a scalar, a member, an element, the class they
# are part of or an alias of it, and whether Clang shows the read by a conversion,
# by an update or by nothing, as in braces. A plain write is an effect: what was
# known of the storage it may reach is not known after it. An operand that is not
# evaluated reads nothing.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/volatile-storage.XXXXXX")

accept volatile_storage

unseen=": the object is volatile, so its value may change by means no statement of the program shows (SPEC.md E.21)"
converted() {
    printf '%s' "implicit conversion from '$1' to '$2' is not modeled$unseen"
}
word="$(converted 'const volatile unsigned int' 'unsigned int')"
updated="an update reads what it writes, and a read of an object of type 'volatile int' is not modeled$unseen"
braced="type 'const volatile unsigned int' is not modeled"
refuse volatile_storage/reads \
    26:15 "$word" 33:15 "$word" 40:15 "$word" 47:15 "$word" 54:15 "the pointee of 'p' is not modeled" \
    61:15 "$word" 68:15 "$word" 75:15 "$word" 82:15 "the pointee of 'p' is not modeled" \
    90:19 "$word" 100:19 "$word" 110:14 "$(converted 'const volatile int' 'int')" \
    121:19 "$(converted 'volatile unsigned int' 'unsigned int')" 129:15 "$updated" 137:15 "$updated" \
    145:15 "$word" 153:31 "$word" \
    165:15 "$braced" 173:15 "$braced" 181:15 "$braced" \
    189:15 "a read of an object of type 'const volatile unsigned int' is not modeled$unseen" \
    196:19 "type 'volatile unsigned int' is not modeled"

unproven() {
    printf '%s' "return path '$1 path 1' does not satisfy its contract"
}
refuse volatile_storage/facts \
    18:12 "$(unproven known_of_an_alias)" 27:12 "$(unproven known_of_a_member)" \
    43:12 "$(unproven known_before_a_call)" \
    50:16 "this value is not shown to satisfy refinement type 'Positive'"

echo "no verified body or clause reads volatile storage, and a write of it ends what was known of what it may reach"
