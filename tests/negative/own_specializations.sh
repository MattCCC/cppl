#!/usr/bin/env bash
# SPEC: STDMODEL-001, DECLCOVER-031
#
# What the library's templates promise holds of what the library gives. A class
# the program specializes or defines is a class of its own, whose members promise
# nothing, a function it adds to namespace std is one of its own, and a unit that
# specializes one function or one member of the library's is refused as a whole,
# since the library's other functions call it. An instantiation the program names
# is the library's like any other.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/own-specializations.XXXXXX")

accept own_specializations

# calls <verified function> <function of the program's>
calls() {
    printf '%s' "verified function '$1' has a body this implementation cannot state as a value: it calls a" \
        " function that is not declared pure, so its value is not a mathematical function of its arguments: '$2'"
}
refuse own_specializations/classes \
    62:15 "$(calls starts_empty std::optional::optional)" \
    69:15 "$(calls starts_empty_by_a_partial_one std::optional::has_value)" \
    76:22 "$(calls holds_two std::array::size)" \
    82:14 "$(calls keeps_the_order std::pair::pair)" \
    89:19 "$(calls limit std::numeric_limits::max)" \
    95:15 "it uses 'std::unique_ptr' at line 98, a unique owning pointer (SPEC.md STDOBL-024), which this"
refuse own_specializations/definition 14:22 "$(calls holds_two std::array::size)"
refuse own_specializations/overloads \
    64:19 "$(calls moved_as_it_was std::move)" \
    72:19 "verified function 'read_as_it_was' has a body this implementation cannot state as a value: the object of" \
    79:15 "$(calls nothing_equals_none std::operator==)" \
    86:15 "$(calls other_pairs_differ std::operator==)" \
    94:19 "$(calls first_of std::get)" \
    100:15 "$(calls holds_a_number std::holds_alternative)" \
    107:15 "$(calls made_of_a_value std::make_optional)" \
    114:22 "verified function 'elements_stay' has a body this implementation cannot state as a value: 'taken' is"

# replaces <function or member of the library's>
replaces() {
    printf '%s' "function '$1' has a symbol that is not the program's to give: it specializes what the standard" \
        " library gives, whose other functions call it, and nothing proves that it does what the library's does" \
        " ([namespace.std]); write a function of the program's own instead (SPEC.md DECLCOVER-031)"
}
refuse own_specializations/functions \
    19:55 "$(replaces std::array::size)" \
    23:44 "$(replaces std::max)" \
    27:35 "$(replaces std::forward)" \
    33:23 "$(replaces std::swap)"
