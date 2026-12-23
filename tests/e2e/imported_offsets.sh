#!/usr/bin/env bash
# SPEC: REFINEOBL-001, MODULE-001
#
# A header a unit imports as a module stays out of the unit's text, and what it
# declares is read as that file declares it (`fixtures/imported_offsets`): a
# plain alias of the header is a plain type beside a refinement of the unit, a
# parameter of it carries no predicate, and one of the refinement carries its
# own. Both contracts are proven with nothing unresolved and the program
# returns what they state. The unit in which the alias stands at the offset of
# the refinement and was read as it is refused by
# `negative/imported_offsets.sh`.
set -euo pipefail
CPPL="$1"
UNIT="$2/imported_offsets"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/imported-offsets.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# Compiled as the refused unit is: from its directory, under its own name.
cd "$UNIT"
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -fmodules "-fmodules-cache-path=$run/cache-$standard" \
        -fmodule-map-file=module.modulemap consumer.cpp -o "$run/program-$standard" \
        --cppl-trust-report > "$run/report-$standard"
    for line in 'Function contracts proven: +2' '  partial correctness only: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report-$standard"; then
            echo "imported_offsets ($standard) does not report '$line'" >&2
            cat "$run/report-$standard" >&2
            exit 1
        fi
    done
    "$run/program-$standard" || fail "the program does not return what its contracts state ($standard)"
done
echo 'declarations of an imported file read as that file declares them'
