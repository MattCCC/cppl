#!/usr/bin/env bash
# SPEC: CLASS-044, CLASS-020, EXCEPT-001
# RFC 0076; AGENTS.md 11, 16, 23
#
# What a class holding references does not get to say.
#
# The destructor of a guard writes the variable its local was bound to
# wherever the local's lifetime ends. A claim that the variable keeps its
# value there, that the destructors run in another order or once where they
# run twice, that the destructor's precondition is not owed, that an object
# which may be the variable is left alone, or that two members are two objects
# is refused by proof. A class that holds a reference beside a value or a
# reference to what is no unrefined integer, a constructor that does anything
# with its parameter but bind it, a member function or a constructor's clause
# that names the member, and a local that is no block's own outside every
# loop and lambda, bound to a variable of its body, are refused by name. The
# fixture `bound_members.cpp` must fail for each of these reasons, stated
# where it was written, in every supported standard, and nothing in it may be
# described as proven. The accepted twin is driven by `e2e/bound_members.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bound-members.XXXXXX")

body() {
    echo "bound_members.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}
constructor() {
    echo "bound_members.cpp:$1: error [unsupported-semantics]: verified constructor '$2' is not verified by this implementation: $3"
}
path() {
    echo "bound_members.cpp:$1: error [kernel-rejection]: return path '$2 path $3' does not satisfy its contract"
}
unbound="is bound to anything but a parameter the constructor takes by reference to the member's type and names nowhere else (SPEC.md CLASS-044)"
outside="'place' is a reference member, which designates storage outside the object that may be any place, another member of this object included (SPEC.md CLASS-010, CLASS-015)"
variable="binds its reference member 'place' to what is not a variable or a parameter of this function holding one integer or 'bool' this body tracks (SPEC.md CLASS-044)"
by_value="and a verified constructor takes scalars, records, arrays and library sums by value or by reference to const only (SPEC.md CLASS-015)"

for standard in c++17 c++20 c++23 c++26; do
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/bound_members.cpp" -o "$run/bound.$standard" \
        > "$run/bound.$standard.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then
        echo "bound_members.cpp ended with status $status ($standard)" >&2
        cat "$run/bound.$standard.log" >&2
        exit 1
    fi
    if [ -e "$run/bound.$standard" ]; then
        echo "a program was produced for bound_members.cpp ($standard)" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/bound.$standard.log"; then
        echo "bound_members.cpp was described as proven ($standard)" >&2
        cat "$run/bound.$standard.log" >&2
        exit 1
    fi
    for diagnostic in \
        "$(path 78:6 'Apart::~Apart' 1)" \
        "$(constructor 85:23 'Mixed::Mixed' "its parameter 'p' has type 'unsigned int &', $by_value")" \
        "$(constructor 94:23 'Constant::Constant' "its class's member 'place' is a reference member, which designates storage outside the object that may be any place, another member of this object included")" \
        "$(constructor 103:23 'Wide::Wide' "its parameter 'p' has type 'double &', $by_value")" \
        "$(constructor 112:23 'Bounded::Bounded' "its parameter 'p' has type 'Small &', $by_value")" \
        "$(constructor 121:23 'Writes::Writes' "its reference member 'place' $unbound")" \
        "$(body 132:23 'Through::Through' "$outside")" \
        "$(constructor 143:23 'Dangling::Dangling' "its reference member 'place' $unbound")" \
        "$(constructor 154:14 'Global::Global' "its reference member 'place' $unbound")" \
        "$(constructor 168:14 'Delegates::Delegates' "it delegates to another constructor, and a reference member is bound only by the constructor that names it (SPEC.md CLASS-044)")" \
        "$(constructor 182:14 'Copies::Copies' "a copy or move needs a local definition, one source and direct unrefined integer or boolean members without mutable storage or bases (SPEC.md CLASS-015, STORAGE-007, STORAGE-008)")" \
        "bound_members.cpp:192:18: error [unsupported-semantics]: the postcondition of verified function 'States::States' is not modeled by this implementation: $outside" \
        "$(body 205:19 'Named::set' "$outside")" \
        "$(body 211:23 'Named::get' "$outside")" \
        "$(constructor 221:23 'Guard::Guard' "its parameter 'p' has type 'unsigned int &', $by_value")" \
        "bound_members.cpp:226:14: error [unsupported-semantics]: verified destructor 'Guard::~Guard' is not verified by this implementation: it is a destructor of a class template, and what a specialization of the class destroys is not enumerated (SPEC.md CLASS-005, CLASS-015, CLASS-016)" \
        "$(path 259:12 not_run 1)" \
        "$(path 270:12 kept_at_block_end 1)" \
        "$(path 281:12 order_wrong 1)" \
        "$(path 292:12 once_only 1)" \
        "bound_members.cpp:300:21: error [kernel-rejection]: call-site precondition for 'precondition_owed -> Raise::~Raise' is not proven" \
        "$(path 310:2 alias_kept 1)" \
        "$(path 318:9 early_kept 1)" \
        "$(path 321:2 early_kept 2)" \
        "$(path 334:12 throwing_call_kept 1)" \
        "$(path 345:12 other_member_kept 1)" \
        "$(path 356:12 other_member_stated 1)" \
        "$(path 365:12 member_write_forgotten 1)" \
        "$(path 375:12 branch_kept 1)" \
        "$(path 384:12 by_value_kept 1)" \
        "$(body 387:19 in_loop "local 'guard' is of a class holding a reference member, which is followed only for a local declared outside the body of every loop and lambda, in a body that runs no unsafe code (SPEC.md CLASS-044)")" \
        "$(body 397:19 one_for_two "local 'guard' binds two of its reference members to 'x', and a destructor is handed each object once (SPEC.md CLASS-044)")" \
        "$(body 407:19 element "local 'guard' $variable")" \
        "$(body 415:19 field "local 'guard' $variable")" \
        "$(body 423:19 refined "local 'guard' $variable")" \
        "$(body 431:19 temporary "a call statement creates a temporary whose destruction at the statement's end runs a user-provided destructor, which is not modeled (SPEC.md STDMODEL-023)")" \
        "$(body 439:19 extended "local 'guard' has type 'const Reset', which is not modeled")" \
        "$(body 447:19 copied "local 'other' has type 'const Reset', which is not modeled")" \
        "$(body 456:19 handed "local 'guard' is read where it holds no modeled value, such as in its own initializer")" \
        "$(body 465:19 in_lambda "the lambda at line 469 declares local 'guard', whose destructor would run where its body ends, which is not modeled where a lambda is called (SPEC.md CLASS-005, CONSTRUCT-078)")" \
        "$(body 476:16 made "constructing 'Reset' runs a constructor that is not modeled: a value of a class is formed in a verified body only by an aggregate initializer, a copy or a move (SPEC.md CLASS-015)")" \
        "$(body 482:19 of_template "local 'guard': destruction subobject is incomplete, a union or a template specialization")" \
        "bound_members.cpp:496:17: error [unsupported-semantics]: verified function 'of_mixed' cannot be stated to the formal core: 'Mixed::Mixed' is not available to the formal core as a definition" \
        "$(body 500:19 of_writes "local 'guard' is initialized by 'Writes::Writes', which is not modeled: its reference member 'place' $unbound")" \
        "$(body 508:19 of_global "local 'guard' is initialized by 'Global::Global', which is not modeled: its reference member 'place' $unbound")"; do
        if ! grep -qF -- "$diagnostic" "$run/bound.$standard.log"; then
            echo "bound_members.cpp did not fail for the stated reason ($standard): $diagnostic" >&2
            cat "$run/bound.$standard.log" >&2
            exit 1
        fi
    done
done
