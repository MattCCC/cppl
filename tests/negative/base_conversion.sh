#!/usr/bin/env bash
# Derived-to-base conversions that must be refused (SPEC.md CLASS-015,
# CONSTRUCT-148).
#
# A base is modeled as members of its derived class only where it is a base
# subobject of the class once and provides no copy constructor of its own.
# A field is selected by its declaration. Each program here derives
# otherwise, uses a derived object in a way that model does not follow -- a
# pointer to the base, a base initialized without braces of its own, a base's
# member function called through a pointer, a base handed to unsafe code and a
# base of an object followed whole -- or claims a base's member where the
# derived class's own is meant, or the value it held before a call wrote it.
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
# A repeated nonvirtual subobject and a base providing a copy constructor
# still block decomposition. The two valid field reads in the same file
# must prove, including when two inherited fields have the same spelling.
status=0
"$CPPL" prove -std=c++20 "$FIXTURES/base_conversion_bases.cpp" > "$run/fields" 2> "$run/fields.errors" || status=$?
test "$status" = 1
grep -Fq "contract of 'shadowed': PROVEN, 1 of 1 obligations proven" "$run/fields"
grep -Fq "contract of 'both': PROVEN, 1 of 1 obligations proven" "$run/fields"
refuse hidden_members \
    "error [proof-failure]: verified function 'confused' does not satisfy its contract" \
    "error [proof-failure]: verified function 'overwritten' does not satisfy its contract" \
    "error [unsupported-semantics]: verified function 'offset' has a body" \
    "reference 'part' must bind a local" \
    "error [kernel-rejection]: an operation in verified function 'uninitialized' is not shown to have defined behavior" \
    "read of a member its constructor left uninitialized: 'object.Base::tag'"
refuse base_conversion_bases \
    "base_conversion_bases.cpp:45:19: error [unsupported-semantics]: verified function 'twice' $body: 'const Twice' $undecomposed: its base 'Plain' is a base subobject of it more than once, so a member of it names no one member (SPEC.md CLASS-015)" \
    "base_conversion_bases.cpp:66:5: error [kernel-rejection]: return path 'dynamic path 1' does not satisfy its contract" \
    "base_conversion_bases.cpp:82:5: error [kernel-rejection]: return path 'built path 1' does not satisfy its contract" \
    "base_conversion_bases.cpp:95:19: error [unsupported-semantics]: verified function 'copied' $body: 'const FromCopied' $undecomposed: its base 'Copied' declares a constructor, destructor or member template whose lifetime or instantiation semantics are not modeled through a base (SPEC.md CLASS-015)"

# SPEC: CLASS-015, CLASS-021, CONSTRUCT-148
# A pointer to the base, a base initialized without braces of its own, a base's
# member function called through a pointer, a base handed to unsafe code and a
# write that may invalidate a refined member are refused. A copy of the base, a base a
# callee writes, and one a write of the same call reaches hold the values the
# object's own members do, so a false claim about one is refused.
refuse base_conversion_uses \
    "base_conversion_uses.cpp:38:19: error [unsupported-semantics]: verified function 'through_pointer' $body: local 'pointer' has type 'const Plain *', which is not modeled" \
    "base_conversion_uses.cpp:46:19: error [unsupported-semantics]: verified function 'pointer_cast' $body: an explicit conversion from 'const Plain *' to 'const Plain *' is not modeled" \
    "base_conversion_uses.cpp:55:5: error [kernel-rejection]: return path 'value_cast path 1' does not satisfy its contract" \
    "base_conversion_uses.cpp:58:19: error [unsupported-semantics]: verified function 'elided' $body: local 'extended' of type 'Extended' initializes its base 'Plain' without braces of its own, and an initializer that leaves out a base's braces is not modeled" \
    "base_conversion_uses.cpp:68:5: error [kernel-rejection]: return path 'base_call path 1' does not satisfy its contract" \
    "base_conversion_uses.cpp:75:5: error [kernel-rejection]: return path 'written path 1' does not satisfy its contract" \
    "base_conversion_uses.cpp:89:12: error [kernel-rejection]: return path 'aliased path 1' does not satisfy its contract" \
    "base_conversion_uses.cpp:101:19: error [unsupported-semantics]: verified function 'unsafe_read' $body: 'overwritten' has unsafe code that may write the derived object handed to it as its base 'Plain' beyond that base, which is not modeled (SPEC.md CLASS-015)" \
    "base_conversion_uses.cpp:108:19: error [unsupported-semantics]: verified function 'pointer_call' $body: this call converts its object to a base class, whose place in the object is not modeled: the object is reached through a pointer, whose capability is stated for its own type only (SPEC.md CLASS-015)" \
    "base_conversion_uses.cpp:135:5: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Ordered'" \
    "out after copy_tag(..., out) == const Plain{...}.tag" \
    "base_conversion_uses.cpp:142:2: error [kernel-rejection]: return path 'marked_whole path 1' does not satisfy its contract"

# SPEC: CLASS-015, CLASS-021
# A base that holds a pointer is no value assembled from its members: a derived
# object handed on as it to a callee that may write it, or read as it while the
# same call writes what may be it, is refused by name.
refuse base_conversion_untracked \
    "base_conversion_untracked.cpp:28:15: error [unsupported-semantics]: verified function 'handed_to_a_writer' $body: 'touch' may write the derived object handed to it as its base 'Held', which this body does not track member by member (SPEC.md CLASS-015)" \
    "base_conversion_untracked.cpp:34:19: error [unsupported-semantics]: verified function 'read_while_written' $body: 'tag_then_set' reads 'holding' as its base 'Held', and a write the call makes may reach it; the post-state of a base subobject is not modeled (SPEC.md CLASS-015)"
