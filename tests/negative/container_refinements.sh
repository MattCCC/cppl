#!/usr/bin/env bash
# SPEC: REFINE-003, REFINE-010, REFINE-042, REFINE-061, STDMODEL-013, STDMODEL-021
#
# A local whose type refines a whole vector, string or span owes the predicate
# where it is made and wherever it is changed, however its type is spelled, and
# what reads it later relies on that. What an unsafe block leaves is not relied on.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/container-refinements.XXXXXX")

accept container_refinements

owed() {
    printf '%s' "this value is not shown to satisfy refinement type '$1'"
}
refuse container_refinements/made \
    33:14 "$(owed NonEmpty)" 39:14 "$(owed NonEmpty)" 45:9 "$(owed Two)" 51:15 "$(owed Sized)" \
    57:23 "$(owed NonEmpty)" 64:29 "$(owed NonEmpty)" 70:23 "$(owed NonEmpty)" \
    76:11 "$(owed Named)" 82:18 "$(owed Named)" \
    88:15 "$(owed NonEmpty)" 95:22 "$(owed Sized)" 101:19 "$(owed NonEmpty)"
refuse container_refinements/changed \
    14:5 "$(owed NonEmpty)" 22:5 "$(owed NonEmpty)" 29:5 "$(owed NonEmpty)" 37:5 "$(owed NonEmpty)" \
    45:35 "$(owed NonEmpty)" 53:5 "$(owed NonEmpty)" 66:5 "$(owed NonEmpty)" 73:32 "$(owed NonEmpty)" \
    81:5 "$(owed NonEmpty)" 100:5 "$(owed NonEmpty)" \
    91:12 "return path 'after_an_unsafe_block path 1' does not satisfy its contract"

# std::span came with C++20.
standards=(c++20 c++23 c++26)
refuse container_refinements/views 12:12 "$(owed Window)"

echo "a local that refines a whole container satisfies its predicate wherever it is made and changed"
