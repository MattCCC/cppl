#!/usr/bin/env bash
# SPEC: MEM-024, MEM-025, MEM-028, MEM-031
# The resource specification intrinsics of the memory safety profile (RFC 0031
# MSP-045, MSP-047, MSP-055, MSP-056) refused, never compiled as unchecked calls.
#
# `resource_intrinsics` states `owns`, `alive`, `aliases`, `disjoint` and
# `borrows` where a rule admits them, one beside a member function of the same
# name. Under `--cppl-profile=memory-safe` each clause is read as the intrinsic
# and refused by name, since no certificate is checked for one yet. Outside
# the profile none of the names is an intrinsic: each is ordinary C++, here a
# name nothing declares. `resource_intrinsics_forms` states one under `||`, under a null
# test and inside an expression, each refused by the rule it breaks. Every error
# is pinned, in C++17, C++20 and C++23.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/resource-intrinsics.XXXXXX")" && pwd)

# refuse <name> <standard> <options> <diagnostic>...: the unit is refused, no
# object is written, and exactly the stated errors are reported.
refuse() {
    local name="$1" standard="$2" options="$3"
    shift 3
    local log="$run/$name.$standard.log" object="$run/$name.$standard.o" status=0
    # shellcheck disable=SC2086 # the options are words
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" $options -c "$name.cpp" -o "$object") > "$log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then
        echo "$name ($standard, $options) ended with status $status, not a refusal" >&2
        cat "$log" >&2
        exit 1
    fi
    if [ -e "$object" ]; then
        echo "an object was written for $name ($standard, $options)" >&2
        exit 1
    fi
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$log"; then
            echo "$name ($standard, $options) did not fail for the stated reason: $diagnostic" >&2
            cat "$log" >&2
            exit 1
        fi
        errors=$((errors + 1))
    done
    if [ "$(grep -c 'error \[' "$log")" -ne "$errors" ]; then
        echo "$name ($standard, $options) was refused for more reasons than its cases state" >&2
        cat "$log" >&2
        exit 1
    fi
}

stated=resource_intrinsics.cpp
forms=resource_intrinsics_forms.cpp
unchecked='is a resource specification intrinsic of the memory safety profile (SPEC.md MEM-024); no contract stating one is checked yet, since no resource certificate is produced for the resource checker to check it by (RFC 0031 MSP-055)'
unmodeled='is not modeled by this implementation'

for standard in c++17 c++20 c++23; do
    refuse resource_intrinsics "$standard" --cppl-profile=memory-safe \
        "$stated:10:5: error [unsupported-semantics]: the precondition of verified function 'consume' $unmodeled: 'owns' $unchecked" \
        "$stated:13:5: error [unsupported-semantics]: the precondition of verified function 'observe' $unmodeled: 'alive' $unchecked" \
        "$stated:17:5: error [unsupported-semantics]: the postcondition of verified function 'lend' $unmodeled: 'borrows' $unchecked" \
        "$stated:25:9: error [unsupported-semantics]: the precondition of verified function 'Tracker::watch' $unmodeled: 'alive' $unchecked"

    # The same names outside the profile are ordinary C++.
    refuse resource_intrinsics "$standard" "" \
        "$stated:10:14: error [cpp-semantic]: use of undeclared identifier 'owns'" \
        "$stated:13:23: error [cpp-semantic]: use of undeclared identifier 'alive'" \
        "$stated:13:35: error [cpp-semantic]: use of undeclared identifier 'aliases'" \
        "$stated:13:52: error [cpp-semantic]: use of undeclared identifier 'disjoint'" \
        "$stated:17:14: error [cpp-semantic]: use of undeclared identifier 'borrows'"
    if grep -qF 'resource specification intrinsic' "$run/resource_intrinsics.$standard.log"; then
        echo "an intrinsic was read outside the profile ($standard)" >&2
        exit 1
    fi

    refuse resource_intrinsics_forms "$standard" --cppl-profile=memory-safe \
        "$forms:8:5: error [unsupported-semantics]: 'owns' states resources, so it stands only as a top-level conjunct of the clause, never under '||' (SPEC.md MEM-028)" \
        "$forms:11:5: error [unsupported-semantics]: 'owns' under a null test is refused: a guarded capability states only 'readable(p)' or 'writable(p)' of one object, until a rule of its own is specified (SPEC.md MEM-031)" \
        "$forms:14:5: error [unsupported-semantics]: 'alive(...)' stands inside an expression here, where no resource may: an intrinsic stands only as a top-level conjunct of the clause (SPEC.md MEM-028); to call an ordinary function, qualify it, as in '::alive(...)'"
done
echo 'resource intrinsics refused by name under the profile, ordinary C++ outside it, and refused by rule where no rule admits them'
