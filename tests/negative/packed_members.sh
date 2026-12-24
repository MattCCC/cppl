#!/usr/bin/env bash
# SPEC: DEFINEDBEHAVIOR-011
#
# What a reference, a pointer and a member function do to an object is compiled
# for the alignment of its type. A member of a packed class, a variable or an
# alias that states a lower alignment may lie where that does not hold, so a
# verified body hands none of them on, and creates no object there by a function
# of its class. Read, written or copied by its name, such a member is modeled.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/packed-members.XXXXXX")

accept packed_members

# hands <verified function> <what it names> <line> <type>
hands() {
    printf '%s' "verified function '$1' has a body this implementation cannot state as a value: it hands on '$2' at" \
        " line $3, which lies at an address aligned to 1 byte where '$4' is aligned to 4: what a reference, a" \
        " pointer or a member function does there is undefined; read and write it by its name, or copy it (SPEC.md" \
        " DEFINEDBEHAVIOR-011)"
}
refuse packed_members/handed_on \
    38:23 "$(hands Packed::of_this number 41 'unsigned int')" \
    71:19 "$(hands argument number 74 'unsigned int')" \
    77:19 "$(hands written values 80 'unsigned int')" \
    84:19 "$(hands local number 87 'unsigned int')" \
    91:19 "$(hands object inner 94 Inner)" \
    97:19 "$(hands element inners 100 Inner)" \
    103:19 "$(hands part value 106 'unsigned int')" \
    109:19 "$(hands whole_array values 112 'unsigned int[2]')" \
    116:19 "$(hands captured number 119 'unsigned int')" \
    125:19 "$(hands inside_a_lambda number 129 'unsigned int')" \
    134:19 "$(hands library number 137 'unsigned int')" \
    140:19 "$(hands constructed number 143 'unsigned int')" \
    147:19 "$(hands anonymous hidden 150 'unsigned int')" \
    153:19 "$(hands inherited derived 156 Base)" \
    159:19 "$(hands within number 162 'unsigned int')" \
    167:19 "$(hands by_an_alias place 170 'unsigned int')" \
    173:19 "$(hands lowered number 177 'unsigned int')" \
    185:19 "$(hands bound_name number 189 'unsigned int')" \
    192:19 "$(hands chosen number 195 'unsigned int')" \
    206:19 "$(hands second_base second 209 Base)"

# creates <verified function> <class> <line> <part> <class of the part>
creates() {
    printf '%s' "verified function '$1' has a body this implementation cannot state as a value: it creates or" \
        " destroys an object of '$2' at line $3, which holds '$4' at an address aligned to 1 byte where '$5' is" \
        " aligned to 4: what the functions of '$5' do to it there is undefined (SPEC.md DEFINEDBEHAVIOR-011)"
}
refuse packed_members/created \
    39:23 "$(creates Holder::Holder Holder 39 counted Counted)" \
    48:23 "$(creates Derived::Derived Derived 48 Counted Counted)" \
    76:19 "$(creates made Holder 79 counted Counted)" \
    83:19 "$(creates listed Listed 86 counted Counted)" \
    90:19 "$(creates ended Ended 93 ending Ending)" \
    97:19 "$(creates boxed Boxed 100 number 'std::optional<unsigned int>')" \
    104:19 "$(creates preset Frame 107 held Preset)" \
    119:19 "$(hands left_out values 113 'unsigned int')" \
    125:19 "$(hands generic values 129 'unsigned int')" \
    134:19 "$(hands ranged values 137 'unsigned int[2]')"
