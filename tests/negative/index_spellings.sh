#!/usr/bin/env bash
# SPEC: REFINE-001, REFINE-003, REFINE-004, REFINE-010, REFINE-015, DEP-002
#
# A refinement holds at the indices of the application that names it, however
# the declaration reaches it: a contract false by one is refused behind every
# alias. Where the family is named in another place than the type Clang gives,
# its indices are no evidence of that type and the declaration is refused, and a
# refinement whose base type hides its name is refused where it is declared.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/index-spellings.XXXXXX")

accept index_spellings

unmet() {
    printf '%s' "return path '$1 path 1' does not satisfy its contract"
}
unshown="this value is not shown to satisfy refinement type 'Below'"
refuse index_spellings/false_contracts \
    43:5 "$(unmet by_alias_template)" 49:5 "$(unmet by_two_templates)" 55:5 "$(unmet by_default)" \
    61:5 "$(unmet by_class_scope)" 67:5 "$(unmet by_template_scope)" 73:5 "$(unmet of_an_object)" \
    80:5 "$(unmet by_parameter)" 88:13 "$unshown" 89:2 "$unshown" 95:5 "$(unmet by_local)" 104:17 "$unshown" \
    111:22 "$unshown" 119:22 "$unshown"

unresolved="refinement 'Below' has unresolved or ill-typed index arguments (SPEC.md REFINE-015, DEP-002)"
refuse index_spellings/other_applications \
    24:60 "$unresolved" 25 "$unresolved" 30:60 "$unresolved" 31 "$unresolved" 36:51 "$unresolved" 37 "$unresolved" \
    42:60 "$unresolved" 43 "$unresolved" 48:56 "$unresolved" 49 "$unresolved" 54:57 "$unresolved" 55 "$unresolved"

hidden() {
    printf '%s' "refinement '$1' has a base type that carries an attribute, which hides the refinement where a" \
        " declaration names it; write the base type without the attribute (SPEC.md REFINE-003)"
}
referred() {
    printf '%s' "refinement '$1' has a base type that is a reference, which has no value a predicate could restrict;" \
        " refine the type referred to (SPEC.md REFINE-001)"
}
refuse index_spellings/hidden_bases \
    8:7 "$(hidden Small)" 10 "$(hidden Below)" 12:7 "$(referred SmallSlot)" 14 "$(referred SlotBelow)"

echo "indices of a refinement are read where the application that names it is written: ok"
