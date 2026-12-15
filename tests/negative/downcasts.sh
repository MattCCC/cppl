#!/usr/bin/env bash
# Downcasts, dynamic_casts and typeid that must be refused (SPEC.md CLASS-015,
# CONSTRUCT-065, CONSTRUCT-074, CONSTRUCT-149, DEFINEDBEHAVIOR-017, EXPR-025).
#
# A downcast is modeled where the object it converts, beneath its conversions
# to bases, is of the class cast to or of one deriving from it, so its dynamic
# type is too. Each claim of `fixtures/downcasts.cpp`, made wrongly, is refused where it
# is written. So is every cast whose object's dynamic type is not known or is
# not the class cast to: a downcast of a complete object of the base, whose
# behavior is undefined, of an object reached through a reference, and of a
# pointer; a dynamic_cast of an object reached through a reference, of a
# pointer and of an object whose dynamic type is known and is not the class
# cast to, which throws; one of an object of a polymorphic class with a virtual
# base, which is not decomposed; and a typeid, whose std::type_info is not
# modeled.
# Each must fail for its own reason, stated where it was written, with no
# other error, and none may be described as proven. The accepted half is driven
# by `e2e/downcasts.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/downcasts.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
    local errors
    errors=$(grep -c ': error \[' "$run/$name.log" || true)
    if [ "$errors" -ne "$#" ]; then
        echo "$name reported $errors errors, not the $# stated" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

body="has a body this implementation cannot state as a value"

# SPEC: CLASS-015, CONSTRUCT-065, CONSTRUCT-149
# Each claim of the accepted fixture, made wrongly.
claims=downcasts_claims.cpp
refuse downcasts_claims \
    "$claims:28:75: error [kernel-rejection]: return path 'from_local path 1' does not satisfy its contract" \
    "$claims:34:75: error [kernel-rejection]: return path 'from_parameter path 1' does not satisfy its contract" \
    "$claims:40:5: error [kernel-rejection]: return path 'from_member path 1' does not satisfy its contract" \
    "$claims:46:5: error [kernel-rejection]: return path 'from_reference path 1' does not satisfy its contract" \
    "$claims:52:51: error [proof-failure]: verified function 'c_style' does not satisfy its contract" \
    "$claims:58:5: error [kernel-rejection]: return path 'dynamic_up path 1' does not satisfy its contract" \
    "$claims:77:75: error [proof-failure]: verified function 'dynamic_polymorphic' does not satisfy its contract"

# SPEC: CONSTRUCT-065, CONSTRUCT-074, CONSTRUCT-149, DEFINEDBEHAVIOR-017, EXCEPT-001, EXPR-025
# Every downcast, dynamic_cast and typeid whose dynamic type is not modeled.
refused=downcasts_refused.cpp
refuse downcasts_refused \
    "$refused:22:19: error [unsupported-semantics]: verified function 'undefined' $body: a cast from 'Base' to 'const Derived' at line 25, a downcast of an object whose dynamic type is 'Base', which is not the target class and does not derive from it: the cast's behavior is undefined (SPEC.md DEFINEDBEHAVIOR-017)" \
    "$refused:28:19: error [unsupported-semantics]: verified function 'unknown' $body: a cast from 'const Base' to 'const Derived' at line 31, a downcast of an object that may be a base subobject of an object of any class deriving from its own: its dynamic type, which the cast requires to be the target class or one deriving from it, is not known here (SPEC.md DEFINEDBEHAVIOR-017)" \
    "$refused:34:19: error [unsupported-semantics]: verified function 'pointer' $body: a cast from 'const Base *' to 'const Derived *' at line 37, a downcast of a pointer: the dynamic type it requires of the object pointed to is not modeled (SPEC.md DEFINEDBEHAVIOR-017)" \
    "$refused:60:19: error [unsupported-semantics]: verified function 'dynamic_unknown' $body: a dynamic_cast at line 63: the object it converts may be a base subobject of an object of any class deriving from its own, so the dynamic type it tests is not known here (SPEC.md DEFINEDBEHAVIOR-017)" \
    "$refused:66:15: error [unsupported-semantics]: verified function 'dynamic_pointer' $body: a dynamic_cast at line 69 converts a pointer, whose result is null where the dynamic type it tests is not the one named: the dynamic type of an object pointed to is not modeled (SPEC.md DEFINEDBEHAVIOR-017)" \
    "$refused:72:19: error [unsupported-semantics]: verified function 'dynamic_throws' $body: a dynamic_cast at line 75 converts an object whose dynamic type is 'Circle', which is not the target class and does not derive from it, so it throws std::bad_cast, and an exception is not modeled (SPEC.md DEFINEDBEHAVIOR-017, EXCEPT-001)" \
    "$refused:86:19: error [unsupported-semantics]: verified function 'dynamic_polymorphic' $body: 'Shared' is not decomposed: its base subobject is not modeled: it has a virtual base and a virtual function, and the lifetime of such an object is not modeled (SPEC.md CLASS-015)" \
    "$refused:92:15: error [unsupported-semantics]: verified function 'same_type' $body: a typeid at line 95: the std::type_info object it yields, which identifies a type, the dynamic type of a polymorphic object's included, is not modeled (SPEC.md EXPR-025)"
