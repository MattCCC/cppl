#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, CLASS-005, CONTRACT-011, REFINEOBL-002, INTERACT-018
#
# Control leaving an unsafe block, attacked (SPEC.md UNSAFE-003, UNSAFE-005,
# C.11, CLASS-005; TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-003, TCB-OBJ-012). Each
# program in `fixtures/negative/unsafe_exits_adv_*` claims what holds only if a
# value the block returns were narrower than its type -- an enumeration's
# enumerators, a fixed type's, a `bool`, a record's member, a signed result --
# if a destructor at the block's `return`, `break`, `continue` or `goto` were
# handed what the block's end resets, if storage the block reaches through a
# reference, a member reference, a pointer, a structured binding's object or a
# bound array, or a name a binding declares, kept its value, if an exception
# the block may raise, by a `throw`, a call, a `new` or a construct this
# implementation does not read, left a lock's scope or
# a constructor, if a constructor's or member function's block
# left a member, a refined one included, as it was or a constructor's `return`
# from the block owed nothing, or if a `continue` from a block inside a switch
# inside a loop did not skip what follows the switch. Each is refused with its
# exact diagnostics, writes no program and is never described as proven; a
# read past an exit after the block revokes a capability and a `goto` into a
# statement after the block are refused by name. The true claims of the same
# constructions are proven and run by `e2e/unsafe_exits_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unsafe-exits-adversarial.XXXXXX")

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

# path <fixture> <line:column> <path> [kind]: that return path is refused.
path() {
    echo "$1.cpp:$2: error [${4:-kernel-rejection}]: return path '$3' does not satisfy its contract"
}

# destroyed <fixture> <line:column> <function>: the destructor run at that exit
# is not shown to be handed what its precondition needs.
destroyed() {
    echo "$1.cpp:$2: error [kernel-rejection]: call-site precondition for '$3 -> Lock::~Lock' is not proven"
}

# positive <line:column>: the refinement is not shown of what the member holds.
positive() {
    echo "unsafe_exits_adv_members.cpp:$1: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Positive'"
}

# unwound <line:column> <function> <reason>: the body is refused, since an
# exception may leave it where it is not modeled.
unwound() {
    echo "unsafe_exits_adv_unwinding.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}

# What follows the site of a constructor holding a lock already constructed.
under_construction="where a base or a member of the object it constructs may already be initialized, and that call is not shown not to end by an exception, which would run that object's destructor where nothing shows what it is handed; evaluate it in an earlier statement (SPEC.md CLASS-005, CLASS-020, TRUST.md TCB-EXCEPT-003)"

# exposed <line:column> <function> <callee> <line>: the call may end by an
# exception while the lock is alive.
exposed() {
    unwound "$1" "$2" "it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

# hidden <line:column> <function> <what> <line>: what Clang runs there, which
# no call in the block spells, may end by an exception while the lock is alive.
hidden() {
    echo "unsafe_exits_adv_hidden.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception"
}

# unread <line:column> <function> <what> <line>: what the block runs there is
# no construct this implementation reads as unable to throw.
unread() {
    echo "unsafe_exits_adv_unread.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it runs $3 at line $4 while local 'lock' is alive, and that is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

# revoked <line:column> <function> <block line>: the read after the block
# needs a capability the block revoked; the block is named by the path given.
revoked() {
    echo "unsafe_exits_adv_targets.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: reading 'p' requires 'readable(p)', which no longer holds after the unsafe block at $FIXTURES/unsafe_exits_adv_targets.cpp:$3: what that block did to the storage was not checked"
}

for standard in c++17 c++20; do
    # SPEC: UNSAFE-005, CONSTRUCT-044
    # A value the block returns is unknown within the result type, which holds
    # 3 for an enumeration of three enumerators, 200 for one whose fixed type
    # is `unsigned char`, `true`, and a negative `int`, member by member.
    refuse unsafe_exits_adv_returns "$standard" \
        "$(path unsafe_exits_adv_returns 24:13 'plain path 1')" \
        "$(path unsafe_exits_adv_returns 36:13 'scoped path 1')" \
        "$(path unsafe_exits_adv_returns 48:13 'falsehood path 1')" \
        "$(path unsafe_exits_adv_returns 68:13 'kinds path 1')" \
        "$(path unsafe_exits_adv_returns 80:13 'signed_result path 1')"

    # SPEC: CLASS-005, CONTRACT-012, UNSAFE-005
    # Each exit runs the destructor of the lock the block names, at a value
    # nothing establishes.
    refuse unsafe_exits_adv_destructors "$standard" \
        "$(destroyed unsafe_exits_adv_destructors 31:13 returned)" \
        "$(destroyed unsafe_exits_adv_destructors 52:17 broken)" \
        "$(destroyed unsafe_exits_adv_destructors 74:17 continued)" \
        "$(destroyed unsafe_exits_adv_destructors 91:17 jumped)"

    # SPEC: UNSAFE-003, UNSAFE-005
    # The block reaches the storage by another name, on the way through and on
    # the path of its `break`.
    refuse unsafe_exits_adv_aliases "$standard" \
        "$(path unsafe_exits_adv_aliases 21:12 'through_reference path 1')" \
        "$(path unsafe_exits_adv_aliases 32:17 'member_reference path 1')" \
        "$(path unsafe_exits_adv_aliases 43:17 'member_pointer path 1')" \
        "$(path unsafe_exits_adv_aliases 54:12 'read_by_binding path 1')" \
        "$(path unsafe_exits_adv_aliases 65:12 'array_binding path 1')" \
        "$(path unsafe_exits_adv_aliases 85:12 'reference_exit path 1')" \
        "$(path unsafe_exits_adv_aliases 85:12 'reference_exit path 2')"

    # SPEC: UNSAFE-003, UNSAFE-005
    # A name a structured binding declares designates the member of the
    # object, or of the copy, the block writes, and a copied array's next
    # element is reached through the one handed over.
    refuse unsafe_exits_adv_bindings "$standard" \
        "$(path unsafe_exits_adv_bindings 21:17 'through_binding path 1')" \
        "$(path unsafe_exits_adv_bindings 32:17 'second_binding path 1')" \
        "$(path unsafe_exits_adv_bindings 43:12 'copied_binding path 1')" \
        "$(path unsafe_exits_adv_bindings 58:12 'copied_array path 1')"

    # SPEC: CLASS-004, CLASS-005, EXCEPT-001
    # The block throws, or calls what may, or allocates, while the lock is
    # alive, a local or a member of the object under construction. A call
    # outside a block that may end by an exception runs the lock's destructor
    # while it holds 1 (Annex K.2).
    refuse unsafe_exits_adv_unwinding "$standard" \
        "$(unwound 31:19 direct "the unsafe block at $FIXTURES/unsafe_exits_adv_unwinding.cpp:35 throws at line 37 while local 'lock' is alive, which would run its destructor as the exception leaves its scope, which is not modeled (SPEC.md CLASS-005, EXCEPT-001)")" \
        "$(exposed 44:19 nested risky 49)" \
        "unsafe_exits_adv_unwinding.cpp:59:5: error [kernel-rejection]: call-site precondition for 'called -> Lock::~Lock' is not proven" \
        "$(exposed 64:19 allocated 'operator new' 69)" \
        "unsafe_exits_adv_unwinding.cpp:82:9: error [kernel-rejection]: call-site precondition for 'Made::Made -> Lock::~Lock' is not proven" \
        "$(unwound 91:14 Blocked::Blocked "it calls 'risky' at line 95 $under_construction")"

    # SPEC: CLASS-005, EXCEPT-001
    # What Clang runs that no call spells may throw: a cast, a typeid, a
    # default argument or member initializer, a destruction, an override. A
    # default argument outside a block that may throw runs the lock's
    # destructor while it holds 1 (Annex K.2).
    refuse unsafe_exits_adv_hidden "$standard" \
        "$(hidden 78:19 cast_held dynamic_cast 83)" \
        "$(hidden 89:19 typeid_held typeid 95)" \
        "$(hidden 101:19 defaulted_held thrower 35)" \
        "$(hidden 112:19 initialized_held thrower 40)" \
        "$(hidden 124:19 temporary_held Raising::~Raising 129)" \
        "unsafe_exits_adv_hidden.cpp:135:19: error [unsupported-semantics]: verified function 'local_held' has a body this implementation cannot state as a value: it runs the initialization of an object of class 'Raising' at line 140 while local 'lock' is alive, and that is not shown not to end by an exception" \
        "$(hidden 147:19 dispatched_held Shape::sides 152)" \
        "unsafe_exits_adv_hidden.cpp:179:5: error [kernel-rejection]: call-site precondition for 'argued_held -> Lock::~Lock' is not proven"

    # SPEC: CLASS-005, EXCEPT-001
    # What the block runs that no construct this implementation reads shows
    # unable to throw, a destructor a 'delete' runs, an iterator's increment,
    # a tuple's 'get', a capture's copy, a member's or base's constructor, a
    # constructor template, a closure's copy, a specialization of a class
    # template, a conversion a braced list applies and a 'thread_local'
    # initialized on its first use, is refused by name, in the block, through
    # a function whose block holds it and in a constructor's block.
    refuse unsafe_exits_adv_unread "$standard" \
        "$(unread 121:19 deleted_held "a 'delete'" 126)" \
        "$(unread 132:19 member_held "the initialization of an object of class 'Holder'" 137)" \
        "$(unread 144:19 base_held "the initialization of an object of class 'Heir'" 149)" \
        "$(unread 156:19 argument_held "the initialization of an object of class 'Outer'" 161)" \
        "$(unread 168:19 ranged_held "a range-based 'for'" 173)" \
        "$(unread 181:19 bound_held "a structured binding" 187)" \
        "$(unread 194:19 captured_held "a lambda expression" 199)" \
        "$(unread 250:19 templated_held "the initialization of an object of class 'Templated'" 255)" \
        "$(unread 275:19 closure_held "the initialization of a lambda's closure" 280)" \
        "unsafe_exits_adv_unread.cpp:296:19: error [unsupported-semantics]: verified function 'specialized_held' has a body this implementation cannot state as a value: it calls 'thrower' at line 293 while local 'lock' is alive, and that call is not shown not to end by an exception" \
        "$(unread 317:19 raises_held "the initialization of an object of class 'Raises'" 322)" \
        "$(unread 337:19 converted_held "a conversion a braced list may apply to a value of class 'Conv'" 342)" \
        "$(unread 357:19 lazy_held "the initialization of the 'thread_local' 'lazy' on its first use" 362)" \
        "$(unread 410:19 member_lazy_held "the initialization of the 'thread_local' 'member_tl' on its first use" 415)" \
        "$(unread 423:19 later_held "the initialization of the 'thread_local' 'later_tl' on its first use" 428)" \
        "$(unread 438:19 elsewhere_held "the initialization of the 'thread_local' 'elsewhere_tl' on its first use" 443)" \
        "$(unread 452:19 templated_tl_held "the initialization of the 'thread_local' 'templated_tl' on its first use" 457)" \
        "$(unread 472:19 partial_tl_held "the initialization of the 'thread_local' 'chosen_tl' on its first use" 477)" \
        "$(unread 483:19 explicit_tl_held "the initialization of the 'thread_local' 'chosen_tl' on its first use" 488)" \
        "$(unread 375:19 morphed_held "a conversion a braced list may apply to a value of class 'Morph'" 380)" \
        "$(unread 389:19 inherited_held "a conversion a braced list may apply to a value of class 'Inheriting'" 394)" \
        "unsafe_exits_adv_unread.cpp:221:5: error [kernel-rejection]: call-site precondition for 'ranged_through -> Lock::~Lock' is not proven" \
        "unsafe_exits_adv_unread.cpp:229:14: error [unsupported-semantics]: verified function 'Counted::Counted' has a body this implementation cannot state as a value: it runs a range-based 'for' at line 233 where a base or a member of the object it constructs may already be initialized, and that is not shown not to end by an exception"

    # SPEC: UNSAFE-003, CONTRACT-011, REFINEOBL-002
    # The block may write any member of the object, and its `return` leaves a
    # constructor before it assigns a member it owes.
    refuse unsafe_exits_adv_members "$standard" \
        "$(path unsafe_exits_adv_members 25:6 'Made::Made path 1')" \
        "$(path unsafe_exits_adv_members 33:14 'built path 1' proof-failure)" \
        "$(positive 45:6)" \
        "$(path unsafe_exits_adv_members 45:6 'Holder::poke path 1')" \
        "$(positive 53:17)" \
        "$(path unsafe_exits_adv_members 53:17 'Holder::leave path 1')" \
        "$(positive 56:9)" \
        "$(path unsafe_exits_adv_members 65:14 'poked path 1' proof-failure)" \
        "unsafe_exits_adv_members.cpp:76:17: error [kernel-rejection]: an operation in verified function 'Partial::Partial' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" \
        "$(path unsafe_exits_adv_members 76:17 'Partial::Partial path 1')" \
        "$(path unsafe_exits_adv_members 80:6 'Partial::Partial path 2')" \
        "$(path unsafe_exits_adv_members 87:14 'partial path 1' proof-failure)"

    # SPEC: UNSAFE-005, INTERACT-018, STMT-008
    # A `continue` from the block skips what follows the switch; a read past
    # an exit needs the capability the block revoked; a `goto` into a later
    # statement is not modeled.
    refuse unsafe_exits_adv_targets "$standard" \
        "unsafe_exits_adv_targets.cpp:24:5: error [kernel-rejection]: loop invariant 'skipped loop at line 24 invariant 2' is not preserved by an iteration" \
        "$(revoked 43:19 after_break 53)" \
        "$(revoked 63:19 after_goto 67)" \
        "$(revoked 78:19 after_switch 84)" \
        "unsafe_exits_adv_targets.cpp:97:19: error [unsupported-semantics]: verified function 'into_nested' has a body this implementation cannot state as a value: a 'goto' to 'inner', a label inside another statement rather than in a statement list enclosing the 'goto', is not modeled"
done

echo 'exits from unsafe blocks that a claim misreads are refused'
