#!/usr/bin/env bash
# What an object whose type refines the whole cannot let through (SPEC.md
# REFINEOBL-002, Annex I.6, REFINE-055): an initialization or an update --
# an assignment to a member, a compound update, a nested assignment, a write to
# a by-value parameter's member, through a reference binding, to a copy a
# decomposition declares, to an element, inside a loop, by a call through a
# reference, by a member function, by an assignment of the whole or of a refined
# member, in an unsafe block -- that leaves a value outside the refinement, even where a later
# write restores it, in the same statement or a later one; and an object left
# indeterminate, which is refused by name. The accepted twin is `fixtures/refined_objects.cpp`, driven by
# `e2e/refined_objects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refined_objects.XXXXXX")

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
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
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# owed <fixture> <line:column> [type]: the refinement is not shown of the value
# the initialization or update at that position leaves.
owed() {
    echo "$1.cpp:$2: error [kernel-rejection]: this value is not shown to satisfy refinement type '${3:-Ordered}'"
}

for standard in c++17 c++20; do
    # SPEC: REFINEOBL-002, REFINE-055
    # An initialization and each update of a member owes the refinement of the
    # value it leaves, even where a later write, in the same statement or a
    # later one, restores it, or where the object ends as the update's value is
    # returned.
    refuse refined_object_write "$standard" \
        "$(owed refined_object_write 12:13)" \
        "$(owed refined_object_write 21:5)" \
        "$(owed refined_object_write 31:5)" \
        "$(owed refined_object_write 41:25)" \
        "$(owed refined_object_write 50:5)" \
        "$(owed refined_object_write 61:5)" \
        "$(owed refined_object_write 72:5)" \
        "$(owed refined_object_write 81:5)" \
        "$(owed refined_object_write 96:9)" \
        "$(owed refined_object_write 108:5)" \
        "$(owed refined_object_write 117:5)" \
        "$(owed refined_object_write 126:12)" \
        "$(owed refined_object_write 134:12)"
    # A call writing a member, a member function writing the object, an
    # assignment of the whole, a refined member's initialization or assignment
    # and an unsafe block, of whose writes nothing is known, owe it too; so
    # does a call in an assigned value, in a whole assignment, in a return or
    # discarded by a comma, of what it leaves before anything after it writes
    # the object again; an object left indeterminate is refused by name.
    refuse refined_object_call "$standard" \
        "$(owed refined_object_call 46:5)" \
        "$(owed refined_object_call 56:5)" \
        "$(owed refined_object_call 66:5 Span)" \
        "$(owed refined_object_call 75:5)" \
        "$(owed refined_object_call 83:12)" \
        "$(owed refined_object_call 92:12)" \
        "$(owed refined_object_call 131:11)" \
        "$(owed refined_object_call 140:5)" \
        "$(owed refined_object_call 149:5)" \
        "$(owed refined_object_call 157:10)" \
        "local 'o' of type 'Ordered', which states a refinement of the whole object, is default-initialized, leaving members with no value its refinement could be owed of, which is not modeled"
    # A member of a class owes it at a member function's write and of what a
    # braced mem-initializer or its own default member initializers leave; a
    # member a constructor default-initializes is refused by name, and an
    # override whose object holds such a member requires more than the function
    # it overrides.
    refuse refined_object_member "$standard" \
        "$(owed refined_object_member 31:9)" \
        "$(owed refined_object_member 50:29)" \
        "$(owed refined_object_member 63:18 WrongOrdered)" \
        "member 'this->p' of type 'Ordered', which states a refinement of the whole object, is default-initialized by this constructor, leaving members with no value its refinement could be owed of, which is not modeled" \
        "override 'Boxed::sides' requires more than 'Shape::sides', which it overrides: its precondition is not shown to follow from the overridden function's"
done

echo 'objects whose type refines the whole are refused where an initialization or an update leaves a value outside it'
