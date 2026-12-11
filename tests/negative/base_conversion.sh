#!/usr/bin/env bash
# Derived-to-base conversions that must be refused (SPEC.md CLASS-015,
# CONSTRUCT-148).
#
# A base is modeled as members of its derived class only where it holds only
# data, is a base subobject of a class declaring no virtual function once, and
# shares no member name with the class's other members. Each program here
# derives otherwise, or uses a derived object in a way that model does not
# follow: a pointer to the base, a copy of the base, a base initialized without
# braces of its own, a base's member function called on the derived object, a
# base its callee may write and a base a write of the same call may reach.
# Each must fail for its own reason, stated where it was written, and none may
# be described as proven. The accepted halves are `fixtures/base_conversion.cpp`
# and `fixtures/multiple_inheritance.cpp`, driven by `e2e/base_conversion.sh`
# and `e2e/multiple_inheritance.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/base_conversion.XXXXXX")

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
}

body="has a body this implementation cannot state as a value"
undecomposed="is not decomposed: its base subobject is not modeled"

# SPEC: CLASS-015, CONSTRUCT-150
# A shadowing member, two bases sharing a member name, a base that is a base
# subobject twice and a base that is polymorphic or constructs are not bases
# whose members the derived class holds as its own.
refuse base_conversion_bases \
    "base_conversion_bases.cpp:14:19: error [unsupported-semantics]: verified function 'shadowed' $body: 'const Shadow' $undecomposed: its member 'tag' has the name of a member of its base, so the name selects no one member (SPEC.md CLASS-015)" \
    "base_conversion_bases.cpp:28:19: error [unsupported-semantics]: verified function 'both' $body: 'const Both' $undecomposed: its member 'tag' has the name of a member of another of its bases, so the name selects no one member (SPEC.md CLASS-015)" \
    "base_conversion_bases.cpp:42:19: error [unsupported-semantics]: verified function 'twice' $body: 'const Twice' $undecomposed: its base 'Plain' is a base subobject of it more than once, so a member of it names no one member (SPEC.md CLASS-015)" \
    "base_conversion_bases.cpp:60:19: error [unsupported-semantics]: verified function 'dynamic' $body: 'const FromDynamic' $undecomposed: its base 'Dynamic' declares a constructor, a destructor, a member template or a virtual function, which creating, destroying or dispatching on the object may run (SPEC.md CLASS-015)" \
    "base_conversion_bases.cpp:76:19: error [unsupported-semantics]: verified function 'built' $body: 'const FromBuilt' $undecomposed: its base 'Built' declares a constructor, a destructor, a member template or a virtual function, which creating, destroying or dispatching on the object may run (SPEC.md CLASS-015)"

# SPEC: CLASS-015, CONSTRUCT-148
# A pointer to the base, a copy of it, a base initialized without braces of its
# own, a base's member function, a base a callee may write, through a mutable
# reference or by unsafe code, and a base a write of the same call may reach
# are refused: the callee's contract describes the base at the value the call
# leaves, which no place states. A member function of the derived class reads
# the base's members as its object's own, and is verified.
refuse base_conversion_uses \
    "base_conversion_uses.cpp:36:19: error [unsupported-semantics]: verified function 'through_pointer' $body: local 'pointer' has type 'const Plain *', which is not modeled" \
    "base_conversion_uses.cpp:44:19: error [unsupported-semantics]: verified function 'pointer_cast' $body: an explicit conversion from 'const Plain *' to 'const Plain *' is not modeled" \
    "base_conversion_uses.cpp:50:19: error [unsupported-semantics]: verified function 'value_cast' $body: an explicit conversion from 'Plain' to 'Plain' is not modeled" \
    "base_conversion_uses.cpp:56:19: error [unsupported-semantics]: verified function 'elided' $body: local 'extended' of type 'Extended' initializes its base 'Plain' without braces of its own, and an initializer that leaves out a base's braces is not modeled" \
    "base_conversion_uses.cpp:63:19: error [unsupported-semantics]: verified function 'base_call' $body: this call converts its object to a base class, and a base subobject is not modeled (SPEC.md CLASS-015)" \
    "base_conversion_uses.cpp:69:19: error [unsupported-semantics]: verified function 'written' $body: 'set_tag' may write the derived object handed to it as its base 'Plain', and the post-state of a base subobject is not modeled (SPEC.md CLASS-015)" \
    "base_conversion_uses.cpp:83:19: error [unsupported-semantics]: verified function 'aliased' $body: 'read_after' reads 'extended' as its base 'Plain', and a write the call makes may reach it; the post-state of a base subobject is not modeled (SPEC.md CLASS-015)" \
    "base_conversion_uses.cpp:99:19: error [unsupported-semantics]: verified function 'unsafe_read' $body: 'overwritten' may write the derived object handed to it as its base 'Plain', and the post-state of a base subobject is not modeled (SPEC.md CLASS-015)"
