#!/usr/bin/env bash
# Virtual functions, overrides and dispatched calls that must be refused
# (SPEC.md CONTRACT-014, CLASS-016 to CLASS-018).
#
# A call through a base runs whichever override the object's dynamic type
# selects, and is verified against the base's contract only because every
# override it may run was checked against that contract. Each program here
# breaks that: an override that requires more or guarantees less, one that is
# not verified, one another unit or a template specialization may declare, one
# that writes more or states a larger measure, and a recursion closed by a
# dispatched call with no measure to compare, whether the call names the
# function or is written as an operator. Each must fail for its own reason,
# stated where it was written, and none may be described as proven. The accepted
# half is `fixtures/virtual_functions.cpp` and `fixtures/virtual_operators.cpp`,
# driven by `e2e/virtual_functions.sh`.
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

refuse empty_dispatch \
    "error [kernel-rejection]: return path 'static_body path 1' does not satisfy its contract" \
    "error [unsupported-semantics]: verified function 'missed_construction' has a body" \
    "local 'derived' of type '(anonymous namespace)::Derived' is declared without an initializer"

# SPEC: CONTRACT-014, CLASS-006, BOUNDARYEX-006, CORPUS-030
# An override's precondition must follow from the overridden function's, and a
# caller through the dispatched call relies on the override that failed.
refuse virtual_rank_sibling "override 'Larger::down' does not state a measure at most that of 'Ranked::down'"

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
    "virtual_base_with_members.cpp:20:23: error [unsupported-semantics]: verified member function 'Derived::get' is not verified by this implementation: its implicit object is not one this implementation models: its class has a base subobject '(anonymous namespace)::Base' with data members, whose storage the receiver model does not follow: its base '(anonymous namespace)::Base' declares a constructor, destructor or member template whose lifetime or instantiation semantics are not modeled through a base (SPEC.md CLASS-015)"

# SPEC: CONTRACT-015, CLASS-018, CLASS-021, TERMINATION-006, INTERACT-036, INTERACT-037
# An override may write no more than the function it overrides may, and states a
# measure no larger, one where that function states one; a dispatched call and a recursion give no more than those
# contracts state.
unchecked="cannot be stated to the formal core: its contract is not checked against that of"
refuse virtual_effects \
    "virtual_effects.cpp:24:19: error [unsupported-semantics]: verified function 'Widened::bump' $unchecked 'Counter::bump', which it overrides: the override may write receiver storage not covered by the base contract" \
    "virtual_effects.cpp:44:23: error [unsupported-semantics]: verified function 'Recorded::get' $unchecked 'Cached::get', which it overrides: the override may write receiver storage not covered by the base contract" \
    "virtual_effects.cpp:65:23: error [unsupported-semantics]: verified function 'Longer::down' $unchecked 'Measured::down', which it overrides: ranked overrides must have the same number of measure components" \
    "virtual_effects.cpp:77:9: error [kernel-rejection]: override 'Raised::down' does not state a measure at most that of 'Measured::down', which it overrides: under the overridden function's precondition, its measure is not shown to be defined and no greater" \
    "virtual_effects.cpp:77:9: note: the override's entry measure is no greater than the named interface's measure (TERMINATION-007)" \
    "virtual_effects.cpp:124:23: error [unsupported-semantics]: verified function 'Unmeasured::down' $unchecked 'Measured::down', which it overrides: it states no measure, and an override of a function that states 'decreases' states one of as many components (SPEC.md CLASS-021)" \
    "virtual_effects.cpp:155:2: error [kernel-rejection]: return path 'settled path 1' does not satisfy its contract" \
    "virtual_effects.cpp:111:2: error [kernel-rejection]: return path 'bumped path 1' does not satisfy its contract" \
    "virtual_effects.cpp:118:31: error [kernel-rejection]: recursive call 'Stuck::stuck -> Stuck::stuck' is not shown to be made at a smaller measure than its caller was entered with" \
    "verified function 'ExtendedRead::read' $unchecked 'Reader::read', which it overrides: the base contract does not supply the override's memory capability"

# SPEC: CLASS-018, CLASS-021, TERMINATION-007
refuse virtual_dispatch_recursion \
    "virtual_dispatch_recursion.cpp:34:12: error [proof-failure]: the termination of verified function 'walk' is not established: its call to 'Node::size' is dispatched on the object's dynamic type and may run 'Pair::size', whose measure is not checked against one 'Node::size' states" \
    "virtual_dispatch_recursion.cpp:34:12: note: a recursive call dispatched on the object's dynamic type is verified only where each override it may run states a measure checked to be at most that of the function it names (SPEC.md TERMINATION-007, CLASS-021)" \
    "virtual_dispatch_recursion.cpp:34:12: error [proof-failure]: the termination of verified function 'walk' is not established: it calls 'Node::size', which reaches it again, and it states no measure" \
    "virtual_dispatch_recursion.cpp:27:16: error [proof-failure]: the termination of verified function 'Pair::size' is not established: it calls 'walk', which reaches it again, and it states no measure"

# SPEC: CLASS-006, CLASS-016, CLASS-017, CLASS-018, EXCEPTCONCUR-002, TERMINATION-007, TUBOUND-001
# TRUST.md TCB-DISPATCH-001, TCB-DISPATCH-002, TCB-UNSAFE-004
# A virtual operator called as an operator, `b(x)` or `b[i]`, is dispatched as it
# is when called by its name: the functions of a pair, `f` and `f_by_name`,
# differ in the form of the call alone and are refused for one reason.
source="virtual_operator_template_override.cpp"
body="has a body this implementation cannot state as a value:"
templated="$body 'Loud', a class template or a class of one, derives from a base and declares a member"
hidden="in a class no declaration of this unit shows; a call dispatched on the object's dynamic type could run that override, which is not checked against the contract (SPEC.md CLASS-016)"
call="$templated 'operator()', so a specialization of it may override 'Meter::operator()' $hidden"
subscript="$templated 'operator[]', so a specialization of it may override 'Meter::operator[]' $hidden"
refuse virtual_operator_template_override \
    "$source:36:19: error [unsupported-semantics]: verified function 'called' $call" \
    "$source:42:19: error [unsupported-semantics]: verified function 'called_by_name' $call" \
    "$source:49:19: error [unsupported-semantics]: verified function 'indexed' $subscript" \
    "$source:56:19: error [unsupported-semantics]: verified function 'indexed_by_name' $subscript" \
    "$source:67:23: error [unsupported-semantics]: verified function 'Holder::held' $call" \
    "$source:73:23: error [unsupported-semantics]: verified function 'Holder::held_by_name' $call"

source="virtual_operator_dispatch.cpp"
unverified="$body its call to 'Gauge::operator()' is dispatched on the object's dynamic type and may run 'Unverified::operator()', which is not verified (SPEC.md CLASS-016)"
clause="is not modeled by this implementation: a virtual call is not modeled here: it runs whichever override the object's dynamic type selects (SPEC.md CLASS-016)"
writing="$body a call dispatched on the object's dynamic type may run 'Counting::operator()', which has unsafe code that may write the object it runs on, storage of a derived class included; such a call is verified only where its target is statically determined (TRUST.md TCB-UNSAFE-004, SPEC.md CLASS-016)"
throwing="in a function declared not to throw, and that call is not shown not to end by an exception, which would end the program through std::terminate, not an exit any path models (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)"
elsewhere="since 'Open' has external linkage and neither it nor the function is final; a call dispatched on the object's dynamic type could run that override, which this unit cannot check against the contract (SPEC.md TUBOUND-001, CLASS-016)"
overridden="may be overridden in a class another translation unit declares, $elsewhere"
index="its call to 'Node::operator[]' is dispatched on the object's dynamic type and may run"
node="its call to 'Node::operator()' is dispatched on the object's dynamic type and may run"
unchecked="whose measure is not checked against one"
refuse virtual_operator_dispatch \
    "$source:19:14: error [unsupported-semantics]: 'Unverified::operator()' overrides verified function 'Gauge::operator()' and is not verified" \
    "$source:32:19: error [unsupported-semantics]: verified function 'passed' $unverified" \
    "$source:38:19: error [unsupported-semantics]: verified function 'passed_by_name' $unverified" \
    "$source:46:14: error [unsupported-semantics]: the precondition of verified function 'supposed' $clause" \
    "$source:53:14: error [unsupported-semantics]: the precondition of verified function 'supposed_by_name' $clause" \
    "$source:83:19: error [unsupported-semantics]: verified function 'kept' $writing" \
    "$source:91:19: error [unsupported-semantics]: verified function 'kept_by_name' $writing" \
    "$source:107:5: error [kernel-rejection]: return path 'kept_past_block path 1' does not satisfy its contract" \
    "$source:117:5: error [kernel-rejection]: return path 'kept_past_block_by_name path 1' does not satisfy its contract" \
    "$source:142:19: error [unsupported-semantics]: verified function 'silent' $body it calls 'Quiet::operator()' at line 145 $throwing" \
    "$source:148:19: error [unsupported-semantics]: verified function 'silent_by_name' $body it calls 'Quiet::operator()' at line 151 $throwing" \
    "$source:174:16: error [proof-failure]: the termination of verified function 'Node::own' is not established: $index 'Pair::operator[]', $unchecked 'Node::operator[]' states" \
    "$source:180:16: error [proof-failure]: the termination of verified function 'Node::own_by_name' is not established: $index 'Triple::operator[]', $unchecked 'Node::operator[]' states" \
    "$source:188:31: error [proof-failure]: the termination of verified function 'Pair::operator()' is not established: $node 'Pair::operator()', $unchecked 'Node::operator()' states" \
    "$source:204:31: error [proof-failure]: the termination of verified function 'Triple::operator()' is not established: $node 'Triple::operator()', $unchecked 'Node::operator()' states" \
    "$source:188:31: error [proof-failure]: the termination of verified function 'Pair::operator()' is not established: it calls 'Node::operator()', which reaches it again, and it states no measure" \
    "$source:204:31: error [proof-failure]: the termination of verified function 'Triple::operator()' is not established: it calls 'Node::operator()', which reaches it again, and it states no measure" \
    "$source:233:19: error [unsupported-semantics]: verified function 'open' $body 'Open::operator()' $overridden" \
    "$source:239:19: error [unsupported-semantics]: verified function 'open_by_name' $body 'Open::operator()' $overridden" \
    "$source:245:19: error [unsupported-semantics]: verified function 'open_index' $body 'Open::operator[]' $overridden" \
    "$source:251:19: error [unsupported-semantics]: verified function 'open_index_by_name' $body 'Open::operator[]' $overridden"

# SPEC: CLASS-005, CLASS-015, CLASS-016, CLASS-017, CLASS-020, CONTRACT-014
# A call that may reach a pure virtual function while an object of an abstract
# class is constructed or destroyed, a virtual destructor that requires more
# than the one it overrides, past a generated one too, one nothing verifies, a
# generated one that runs a member's beside it, and an unmet destruction.
claims="polymorphic_bases_claims.cpp"
reaches="whose class is abstract: a virtual call that reaches a pure virtual function while the object is"
undefined="is undefined behavior (C++ [class.abstract], SPEC.md CLASS-015)"
requires="its precondition is not shown to follow from the overridden function's"
refuse polymorphic_bases_claims \
    "$claims:19:23: error [unsupported-semantics]: verified constructor 'Named::Named' is not verified by this implementation: it calls member function 'Named::label' on the object it constructs, $reaches constructed $undefined" \
    "$claims:33:22: error [unsupported-semantics]: verified destructor 'Closing::~Closing' is not verified by this implementation: it calls virtual function 'Closing::sides' on the object it destroys, $reaches destroyed $undefined" \
    "$claims:46:23: error [unsupported-semantics]: verified constructor 'Handing::Handing' is not verified by this implementation: it uses 'this' other than to name a member of the object it constructs, $reaches constructed $undefined" \
    "$claims:78:9: error [kernel-rejection]: override 'Strict::~Strict' requires more than 'Keeper::~Keeper', which it overrides: $requires" \
    "$claims:86:9: error [kernel-rejection]: override 'Last::~Last' requires more than 'Keeper::~Keeper', which it overrides: $requires" \
    "$claims:91:5: error [unsupported-semantics]: 'Loose::~Loose' overrides verified function 'Keeper::~Keeper' and is not verified" \
    "$claims:94:8: error [unsupported-semantics]: 'Wide::~Wide' overrides verified function 'Keeper::~Keeper' and is not verified" \
    "$claims:117:5: error [kernel-rejection]: call-site precondition for 'left -> Sound::~Sound' is not proven"
