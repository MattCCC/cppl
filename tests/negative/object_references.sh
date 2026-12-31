#!/usr/bin/env bash
# What a reference local to an object cannot hide, and every binding of one
# this implementation does not follow (SPEC.md 12.9, 12.10, CLASS-008,
# UNSAFE-003, I.6).
#
# `object_references_claims` states, for each way `fixtures/object_references.cpp`
# names an object, the value a body that lost the aliasing would have: one from
# before a write through the other name, a sibling's, or the source's of a
# temporary. `object_references_refused` binds a reference to an object chosen
# by a condition, an unreadable pointee, a base subobject, shared
# storage, an object without the refinement the reference states, itself, or an
# element past the array's last,
# copies the object into a lambda, and writes and reads it unsequenced. Each is
# refused where it is written, with no error of another function, and none may
# be described as proven. The accepted half is driven by
# `e2e/object_references.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/object_references.XXXXXX")

# refuse <fixture> <standard> <pattern>...: each pattern matches an error, and
# every error matches a pattern.
refuse() {
    local name="$1"
    local standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted ($standard)" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name ($standard)" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven ($standard)" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    grep ': error \[' "$run/$name.log" > "$run/$name.errors" || true
    local pattern
    for pattern in "$@"; do
        if ! grep -qE "$pattern" "$run/$name.errors"; then
            echo "$name did not fail for the stated reason in $standard: $pattern" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        grep -vE "$pattern" "$run/$name.errors" > "$run/$name.rest" || true
        mv "$run/$name.rest" "$run/$name.errors"
    done
    if [ -s "$run/$name.errors" ]; then
        echo "$name failed for a reason no case states in $standard" >&2
        cat "$run/$name.errors" >&2
        exit 1
    fi
}

# unmet <function> <line of its name> <line of its return>: its contract is not
# shown, as a whole or along its one path.
unmet() {
    echo "object_references_claims\\.cpp:($2|$3):[0-9]+: error \\[(kernel-rejection|proof-failure)\\]:" \
        "(verified function '$1'|return path '$1 path 1') does not satisfy its contract"
}

# unstated <function> <line:column> <reason>
unstated() {
    echo "object_references_refused\\.cpp:$2: error \\[unsupported-semantics\\]: verified function '$1' has a body" \
        "this implementation cannot state as a value: $3"
}

unbound="reference 'pair' must bind a local, a parameter, the implicit object or what a pointer parameter designates, \
or a member or an element of one, of its own type; this reference binding is not modeled"
owed="error \\[(kernel-rejection|proof-failure)\\]: this value is not shown to satisfy refinement type 'Ordered'"

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: 12.9, 12.10, CLASS-008, CONSTRUCT-078, UNSAFE-003, I.6
    refuse object_references_claims "$standard" \
        "$(unmet stale_object 22 29)" \
        "$(unmet stale_reference 32 39)" \
        "$(unmet wrong_sibling 42 49)" \
        "$(unmet bound_again 53 62)" \
        "$(unmet unbound_assignment 65 73)" \
        "$(unmet stale_element 76 83)" \
        "$(unmet live_copy 87 94)" \
        "claims\\.cpp:103:5: error \\[(kernel-rejection|proof-failure)\\]: loop invariant 'in_loop loop at line 103 invariant 2' is not preserved by an iteration" \
        "$(unmet unsafe_write 115 123)" \
        "$(unmet captured 126 136)" \
        "$(unmet Meter::reset 142 147)" \
        "claims\\.cpp:158:5: $owed" \
        "claims\\.cpp:166:20: $owed" \
        "claims\\.cpp:175:5: $owed" \
        "$(unmet other_member 181 186)"

    refuse object_references_refused "$standard" \
        "$(unstated chosen 24:19 "$unbound")" \
        "$(unstated refined_pointee 33:19 "'p' designates an object of type 'Ordered', which states a refinement")" \
        "$(unstated pointed 42:19 "reading 'p' requires 'readable\\(p\\)'")" \
        "$(unstated base_part 50:19 "$unbound")" \
        "$(unstated shared_object 58:19 "'configured' has static storage and is not a constant")" \
        "$(unstated refined_name 65:19 "reference 'ordered' states a refinement the object it names is not declared with")" \
        "$(unstated own_name 75:19 "reference 'pair' names 'pair', which is not an object this body tracks")" \
        "$(unstated copied_capture 82:19 "the lambda at line 87 captures 'pair' by copy, of type 'Pair &'")" \
        "$(unstated unsequenced 94:19 "a side effect inside this expression writes storage the same expression also reads or writes")" \
        "$(unstated past_the_end 107:19 "reference 'pair' names an element of 'pairs' outside its extent")" \
        "$(unstated past_the_row 114:19 "reference 'row' names an element of 'table\\.cells' outside its extent")"
done
