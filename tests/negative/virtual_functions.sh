#!/usr/bin/env bash
# Virtual functions, overrides and dispatched calls that must be refused
# (SPEC.md CONTRACT-014, CLASS-016 to CLASS-018).
#
# A call through a base runs whichever override the object's dynamic type
# selects, and is verified against the base's contract only because every
# override it may run was checked against that contract. Each program here
# breaks that: an override that requires more or guarantees less, one that is
# not verified, one another unit or a template specialization may declare, one
# whose effects or termination the check does not compare. Each must fail for
# its own reason, stated where it was written, and none may be described as
# proven. The accepted half is `fixtures/virtual_functions.cpp`, driven by
# `e2e/virtual_functions.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/virtual_functions.XXXXXX")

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

# SPEC: CONTRACT-014, CLASS-006, BOUNDARYEX-006, CORPUS-030
# An override's precondition must follow from the overridden function's, and a
# caller through the dispatched call relies on the override that failed.
refuse virtual_precondition_strengthened \
    "virtual_precondition_strengthened.cpp:21:9: error [kernel-rejection]: override 'Derived::f' requires more than 'Base::f', which it overrides: its precondition is not shown to follow from the overridden function's" \
    "virtual_precondition_strengthened.cpp:21:9: note: a call through 'Base::f' establishes its precondition only, so the override may require no more (SPEC.md CONTRACT-014)" \
    "virtual_precondition_strengthened.cpp:31:5: error [proof-failure]: return path 'call path 1' does not satisfy its contract" \
    "virtual_precondition_strengthened.cpp:31:5: note: the kernel did not accept the evidence: callee 'Derived::f' is not proven"

# SPEC: CONTRACT-014, CLASS-006, CLASS-017, CORPUS-030, INTERACT-006
refuse virtual_postcondition_weakened \
    "virtual_postcondition_weakened.cpp:21:9: error [kernel-rejection]: override 'Square::sides' does not guarantee the postcondition of 'Polygon::sides', which it overrides" \
    "virtual_postcondition_weakened.cpp:21:9: note: a call through 'Polygon::sides' supposes its postcondition, so under its precondition the override must guarantee it (SPEC.md CONTRACT-014)" \
    "virtual_postcondition_weakened.cpp:30:5: note: the kernel did not accept the evidence: callee 'Square::sides' is not proven"

# SPEC: CLASS-016, CLASS-017
# An override not verified is refused where it is declared, whether or not it
# says it overrides, and a call that may dispatch to it is refused too.
refuse virtual_unverified_override \
    "virtual_unverified_override.cpp:16:14: error [unsupported-semantics]: 'Square::sides' overrides verified function 'Shape::sides' and is not verified" \
    "virtual_unverified_override.cpp:16:14: note: a call through a verified virtual function relies on its contract for every override it may run, so each override states a contract checked against it (SPEC.md CONTRACT-014, CLASS-017)" \
    "virtual_unverified_override.cpp:22:14: error [unsupported-semantics]: 'Pentagon::sides' overrides verified function 'Shape::sides' and is not verified" \
    "virtual_unverified_override.cpp:27:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: its call to 'Shape::sides' is dispatched on the object's dynamic type and may run 'Square::sides', which is not verified (SPEC.md CLASS-016)"
refuse virtual_local_override \
    "virtual_local_override.cpp:13:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: its call to 'Shape::sides' is dispatched on the object's dynamic type and may run 'main::Line::sides', which is not verified (SPEC.md CLASS-016)" \
    "virtual_local_override.cpp:23:18: error [unsupported-semantics]: 'main::Line::sides' overrides verified function 'Shape::sides' and is not verified"

# SPEC: CLASS-016, TUBOUND-001
refuse virtual_open_dispatch \
    "virtual_open_dispatch.cpp:17:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: 'Shape::sides' may be overridden in a class another translation unit declares, since 'Shape' has external linkage and neither it nor the function is final; a call dispatched on the object's dynamic type could run that override, which this unit cannot check against the contract (SPEC.md TUBOUND-001, CLASS-016)"

# SPEC: CLASS-016
# TRUST.md TCB-DISPATCH-002
refuse virtual_template_override \
    "virtual_template_override.cpp:21:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: 'Wrapped', a class template or a class of one, derives from a base and declares a member 'sides', so a specialization of it may override 'Shape::sides' in a class no declaration of this unit shows; a call dispatched on the object's dynamic type could run that override, which is not checked against the contract (SPEC.md CLASS-016)"

# SPEC: CLASS-016, CLASS-017, EDGECASE-037
refuse virtual_qualified_abstract \
    "virtual_qualified_abstract.cpp:22:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: the call names pure virtual function 'Shape::sides' by qualification, and it has no body in this unit to run; its contract describes its overrides (SPEC.md CLASS-014, CLASS-016)"

# SPEC: CLASS-016, UNSAFE-003
# TRUST.md TCB-UNSAFE-004
refuse virtual_unsafe_override \
    "virtual_unsafe_override.cpp:24:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: a call dispatched on the object's dynamic type may run 'Square::sides', which has unsafe code that may write the object it runs on, storage of a derived class included; such a call is verified only where its target is statically determined (TRUST.md TCB-UNSAFE-004, SPEC.md CLASS-016)"

# SPEC: CLASS-011, CLASS-016, VERIFIED-038
refuse virtual_pointer_unreadable \
    "virtual_pointer_unreadable.cpp:21:19: error [unsupported-semantics]: verified function 'probe' has a body this implementation cannot state as a value: reading 'shape' requires 'readable(shape)', which was not established; 'p != nullptr' does not imply it"

# SPEC: CLASS-015, CLASS-017
refuse virtual_base_with_members \
    "virtual_base_with_members.cpp:19:23: error [unsupported-semantics]: verified member function 'Derived::get' is not verified by this implementation: its implicit object is not one this implementation models: its class has a base subobject '(anonymous namespace)::Base' with data members, whose storage the receiver model does not follow: its base '(anonymous namespace)::Base' declares a constructor, destructor or member template whose lifetime or instantiation semantics are not modeled through a base (SPEC.md CLASS-015)"

# SPEC: CONTRACT-015, CLASS-018, TERMINATION-006, INTERACT-036, INTERACT-037
refuse virtual_effects \
    "virtual_effects.cpp:13:27: error [unsupported-semantics]: verified member function 'Counter::bump' is not verified by this implementation: it is a virtual function that may write its object: an override could write storage of a derived class that a caller through the base contract does not know it may, and this implementation does not compare what overrides write (SPEC.md CONTRACT-015, CLASS-018)" \
    "virtual_effects.cpp:24:31: error [unsupported-semantics]: verified member function 'Cached::get' is not verified by this implementation: it is a virtual function whose object has mutable member 'this->cache', which it may write though it is const; what overrides write is not compared (SPEC.md CONTRACT-015, CLASS-018)" \
    "virtual_effects.cpp:36:9: error [unsupported-semantics]: a 'decreases' clause on virtual function 'Measured::down' is not verified by this implementation" \
    "virtual_effects.cpp:36:9: note: a call through it may run any override, and termination is not checked across them; the requested termination obligation must not be accepted unchecked (SPEC.md TERMINATION-006, CLASS-018)" \
    "virtual_effects.cpp:46:9: error [unsupported-semantics]: a memory capability in the contract of virtual function 'Reader::read' is not verified by this implementation" \
    "virtual_effects.cpp:46:9: note: an override's precondition must be implied by the overridden function's, and this implementation does not compare capabilities between them (SPEC.md CONTRACT-014, CLASS-018)"

# SPEC: CLASS-018, TERMINATION-007
refuse virtual_dispatch_recursion \
    "virtual_dispatch_recursion.cpp:33:12: error [proof-failure]: the termination of verified function 'walk' is not established: its call to 'Node::size' is dispatched on the object's dynamic type and may run a function that reaches it again" \
    "virtual_dispatch_recursion.cpp:33:12: note: recursion through a virtual function is not verified: a recursive call is verified only at a smaller measure, and none is compared across the overrides a call through a virtual function may run (SPEC.md TERMINATION-007, CLASS-018)"
