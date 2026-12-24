#!/usr/bin/env bash
# SPEC: STDMODEL-010, STDMODEL-014, STDMODEL-020, STDMODEL-027, STDOBL-024
#
# The elements of a sequence are those of the class its type names, however the
# type is spelled: the arguments of an alias template are its own, and a contract
# that holds of them alone is refused. A refinement that a spelling hides is
# refused where it is written, and so is an element whose spelling is not
# followed in a unit that declares a refinement.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/element-spellings.XXXXXX")

accept element_spellings
accept element_spellings_unrefined

unmet() {
    printf '%s' "return path '$1 path 1' does not satisfy its contract"
}
refuse element_spellings/false_contracts \
    21:5 "$(unmet by_alias_template)" 29:12 "$(unmet by_value)" 36:5 "$(unmet by_alias)" \
    43:5 "$(unmet of_integers)" 50:5 "$(unmet by_second_argument)" 56:5 "$(unmet in_an_array)" \
    63:12 "verified function 'owned' does not satisfy its contract"

# A write owes the refinement of an element whose type a member gives.
owed="this value is not shown to satisfy refinement type 'Small'"
refuse element_spellings/broken_elements 19:17 "$owed" 27:15 "$owed" 35:21 "$owed"

# The declaration that writes such a type is refused, and each clause over it.
held() {
    printf '%s' "refinement 'Small' is written as a template argument of 'std::$1', whose instantiation holds it as its \
base type, where nothing charges its predicate"
}
refuse element_spellings/hidden_refinements \
    19:52 "$(held array)" 20 "$(held array)" 25:50 "$(held array)" 26 "$(held array)" \
    31:37 "$(held vector)" 32 "$(held vector)" 33 "$(held vector)" \
    38:49 "$(held vector)" 39 "$(held vector)" 40 "$(held vector)" \
    45:39 "$(held pair)" 46 "$(held pair)" 46 "$(held pair)" 47 "$(held pair)"

stated="written as the refinement 'Small', which std::array does not state"
refuse element_spellings/hidden_members \
    15:19 "'ByArgument::set' is not verified by this implementation: its implicit object is not one this implementation \
models: member 'this->rows' is a std::array whose element type is $stated" \
    25:19 "'ByName::set' is not verified by this implementation: its implicit object is not one this implementation \
models: member 'this->rows' is a std::array whose element type is $stated" \
    36:15 "local 'data.rows' has type 'std::array<unsigned int, 4>', which is not modeled: its element type is $stated"

unfollowed() {
    printf '%s' "verified function '$1' has a body this implementation cannot state as a value: parameter 'values': its \
element type could not be read from how its type is written"
}
refuse element_spellings/unfollowed 12:15 "$(unfollowed by_trait)" 19:15 "$(unfollowed by_default)"

# C++17 has no std::span.
standards=(c++20 c++23 c++26)
refuse element_spellings/false_views \
    11:12 "$(unmet viewed)" 16:5 "'writable(values)' names elements declared const; no write is permitted"

echo 'the elements of a sequence do not depend on how its type is spelled'
