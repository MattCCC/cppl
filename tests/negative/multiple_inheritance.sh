#!/usr/bin/env bash
# Multiple and virtual inheritance that must be refused (SPEC.md CLASS-015,
# CONSTRUCT-150, CONSTRUCT-151, COVERAGE-053, COVERAGE-054).
#
# A class whose bases each hold only data, none a base subobject of it twice,
# holds every base's members as its own, a virtual base's once. Each claim of
# `fixtures/multiple_inheritance.cpp`, made wrongly, is refused where it is
# written: a member of one base taken for another's, a base handed on or cast
# to taken for the first, by reference or by value, an initializer's elements given to other bases than
# C++ gives them to, a base left out taken for anything but value-initialized,
# a base a constructor leaves default-initialized read, and the shared base of
# a diamond taken for two. So is every use the model does not follow: a class
# that is a base both virtually and otherwise, a base mem-initializer, a second
# base a callee may write, a class with data bases declaring a virtual
# function, a copy of a second base and a second base's member function called
# on the derived object. Each must fail for its own reason, stated where it was
# written, with no other error, and none may be described as proven. The
# accepted half is driven by `e2e/multiple_inheritance.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/multiple_inheritance.XXXXXX")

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
undecomposed="is not decomposed: its base subobject is not modeled"

# SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, DEFINEDBEHAVIOR-010
# Each claim of the accepted fixture, made wrongly.
claims=multiple_inheritance_claims.cpp
refuse multiple_inheritance_claims \
    "$claims:24:9: error [kernel-rejection]: return path 'Both::get_right path 1' does not satisfy its contract" \
    "$claims:37:5: error [kernel-rejection]: return path 'second_side path 1' does not satisfy its contract" \
    "$claims:43:5: error [kernel-rejection]: return path 'second_cast path 1' does not satisfy its contract" \
    "$claims:50:17: error [proof-failure]: verified function 'built' does not satisfy its contract" \
    "$claims:57:17: error [proof-failure]: verified function 'partly' does not satisfy its contract" \
    "$claims:71:18: error [kernel-rejection]: an operation in verified function 'unread' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'meter.left' is not shown to have been assigned on every path that reaches this read" \
    "$claims:106:5: error [kernel-rejection]: return path 'unshared path 1' does not satisfy its contract" \
    "$claims:113:20: error [proof-failure]: verified function 'fresh' does not satisfy its contract" \
    "$claims:120:20: error [proof-failure]: verified function 'blank' does not satisfy its contract" \
    "$claims:126:12: error [kernel-rejection]: return path 'by_value path 1' does not satisfy its contract"

# SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, CONTRACT-011
# Every use of multiple and virtual inheritance the model does not follow.
refused=multiple_inheritance_refused.cpp
refuse multiple_inheritance_refused \
    "$refused:25:19: error [unsupported-semantics]: verified function 'mixed' $body: 'const Mixed' $undecomposed: its base 'Root' is a base subobject of it more than once, so a member of it names no one member (SPEC.md CLASS-015)" \
    "$refused:53:23: error [unsupported-semantics]: verified constructor 'Started::Started' is not verified by this implementation: it initializes base 'Left' in its mem-initializers, and base construction is not modeled (SPEC.md CONTRACT-011, CLASS-015)" \
    "$refused:63:19: error [unsupported-semantics]: verified function 'written' $body: 'set_spare' may write the derived object handed to it as its base 'Right', and the post-state of a base subobject is not modeled (SPEC.md CLASS-015)" \
    "$refused:76:19: error [unsupported-semantics]: verified function 'dispatched' $body: 'const Dispatched' $undecomposed: it declares a virtual function, so dispatch reads an object of it (SPEC.md CLASS-015)" \
    "$refused:82:19: error [unsupported-semantics]: verified function 'sliced' $body: copying 'const Right' from a value of type 'const Both' is not modeled" \
    "$refused:89:19: error [unsupported-semantics]: verified function 'base_call' $body: this call converts its object to a base class, and a base subobject is not modeled (SPEC.md CLASS-015)"
