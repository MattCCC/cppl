#!/usr/bin/env bash
# Verified destructors and the destructions they model that must be refused
# (SPEC.md CONTRACT-012, CLASS-005, STMT-008, DEFINEDBEHAVIOR-010).
#
# A local of a class whose destructor is verified is destroyed where its
# lifetime ends, at the end of its block and at every jump that leaves it, and
# each destruction owes the destructor's precondition and hands it each member.
# Each program here breaks that: an exit leaving the precondition unmet, a
# member left indeterminate until the object's end, and every destruction whose
# meaning the model does not follow: a `delete`, unverified member destructors, a
# lifetime that does not end with a block, a destructor that may throw, one
# that is not verified, and a destruction an exception runs where its
# precondition fails. Each must fail for its own reason,
# stated where it was written, and none may be described as proven. The accepted
# half is `fixtures/destructors.cpp`, driven by `e2e/destructors.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/destructors.XXXXXX")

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

owed() {
    echo "destructor_exits.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> Guard::~Guard' is not proven"
}

body="has a body this implementation cannot state as a value"

refuse destructor_cast_alias "call-site precondition for 'leave_held -> Lock::~Lock' is not proven"

# SPEC: CONTRACT-012, CLASS-005, STMT-008
# The destructor's precondition is owed where each local ends: at a return
# after its value is computed, at a break, a continue and a goto that leave its
# block, at the end of its block and at a break out of a switch, for a local a
# labelled declaration declares too.
refuse destructor_exits \
    "$(owed 24:5 returned)" \
    "$(owed 36:13 broken)" \
    "$(owed 54:13 continued)" \
    "$(owed 67:13 jumped)" \
    "$(owed 78:15 ended)" \
    "$(owed 90:13 switched)" \
    "$(owed 108:5 labelled)"

# SPEC: CLASS-005, DEFINEDBEHAVIOR-010, STORAGE-004
# A destructor reads each member of its object, so one left indeterminate until
# the object's end is read undefined.
refuse destructor_indeterminate \
    "destructor_indeterminate.cpp:18:5: error [kernel-rejection]: an operation in verified function 'unassigned' is not shown to have defined behavior: the destructor run where its object's lifetime ends reads member 'lock.held', which is not shown to have been assigned on every path that reaches that end" \
    "destructor_indeterminate.cpp:18:5: note: a destructor runs on its object where the object's lifetime ends and is handed each of its members, as any member function is; a member holding an indeterminate value there is read undefined (SPEC.md CLASS-005, DEFINEDBEHAVIOR-010)"

# SPEC: CLASS-005, CLASS-016
# A `delete` destroys what no place of the body holds, by dispatch here. A
# member's destructor runs after the body of its object's: one nothing verifies
# refuses that destructor and each local of the class, and a verified one is
# owed its precondition by the body.
refuse destructor_dispatched \
    "destructor_dispatched.cpp:13:15: error [unsupported-semantics]: verified function 'deleted' $body: only if/else, while and for loops, blocks, local declarations, assignments, and return statements are modeled; found a 'delete', which destroys an object no place of this body holds, through the destructor its dynamic type selects where that is virtual (SPEC.md EXPR-027, CLASS-015)" \
    "destructor_dispatched.cpp:25:14: error [unsupported-semantics]: verified function 'Outer::~Outer' $body: destructor 'Inner::~Inner' runs where the object's lifetime ends, and its effects are not modeled: it is not verified (SPEC.md CLASS-020)" \
    "destructor_dispatched.cpp:35:5: error [unsupported-semantics]: verified function 'outer_local' cannot be stated to the formal core: 'Outer::~Outer' is not available to the formal core as a definition" \
    "destructor_dispatched.cpp:46:8: error [kernel-rejection]: call-site precondition for 'Kept::~Kept -> Lock::~Lock' is not proven"

# SPEC: CLASS-005, EXCEPT-001
# An exception leaving a local's scope runs its destructor at the values its
# object holds there (Annex K.2): one thrown, or one a call may end by, while
# the lock is held owes its destructor what it cannot have. A call of a
# function that is not verified is refused whatever it throws.
refuse destructor_exceptions \
    "destructor_exceptions.cpp:21:9: error [kernel-rejection]: call-site precondition for 'thrown -> Lock::~Lock' is not proven" \
    "destructor_exceptions.cpp:40:19: error [unsupported-semantics]: verified function 'unverified_call' $body: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'plain'" \
    "destructor_exceptions.cpp:51:5: error [kernel-rejection]: call-site precondition for 'throwing_call -> Lock::~Lock' is not proven"

# SPEC: CLASS-005, STMT-008
# Initializers remain alive until their statement ends. Both leave
# the lock held. Static storage and early explicit destruction are refused.
refuse destructor_scopes \
    "call-site precondition for 'selected -> Lock::~Lock' is not proven" \
    "call-site precondition for 'counted -> Lock::~Lock' is not proven" \
    "call-site precondition for 'enclosing -> Lock::~Lock' is not proven" \
    "destructor_scopes.cpp:38:19: error [unsupported-semantics]: verified function 'kept' $body: local 'lock' has static storage and is not a constant: it keeps its value from one call to the next, and any code with access to it, another thread's included, may change it, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)" \
    "destructor_scopes.cpp:45:19: error [unsupported-semantics]: verified function 'temporary' $body: 'Lock' is not decomposed: it or a base of it has a user-provided destructor, which runs where an object's lifetime ends and is modeled only where it is verified and the object is a local a block declares (SPEC.md CLASS-005, CLASS-015)" \
    "destructor_scopes.cpp:51:19: error [unsupported-semantics]: verified function 'ended_twice' $body: call does not resolve to an ordinary function" \
    "destructor_scopes.cpp:68:5: error [kernel-rejection]: call-site precondition for 'arrayed -> Lock::~Lock' is not proven" \
    "destructor_scopes.cpp:75:5: error [kernel-rejection]: call-site precondition for 'held -> Lock::~Lock' is not proven"

# SPEC: CLASS-005, CLASS-015, DEFINEDBEHAVIOR-026
# A destructor is declared not to throw, and one that is not verified runs code
# whose effects are not modeled.
refuse destructor_declarations \
    "destructor_declarations.cpp:11:19: error [unsupported-semantics]: verified function 'unverified_local' $body: local 'local': destructor 'Unverified::~Unverified' runs where the object's lifetime ends, and its effects are not modeled: it is not verified (SPEC.md CLASS-020)" \
    "destructor_declarations.cpp:25:14: error [unsupported-semantics]: verified function 'Calls::~Calls' $body: it calls 'plain' at line 28, which is not declared not to throw, and '~Calls' is declared not to throw" \
    "destructor_declarations.cpp:36:14: error [unsupported-semantics]: verified function 'Throws::~Throws' $body: it throws at line 40, and '~Throws' is declared not to throw"

# SPEC: EXCEPT-001, CLASS-005, CLASS-015, CLASS-020, DEFINEDBEHAVIOR-026
# The handlers of a destructor's function-try-block run once the members of its
# object are destroyed, each at what it then holds, so none may name one, and
# one that runs to its end lets the exception reach the destructor's end.
refuse destructor_try_block \
    "destructor_try_block.cpp:18:14: error [unsupported-semantics]: verified function 'Meter::~Meter' $body: a handler of its function-try-block names 'this' at line 22" \
    "destructor_try_block.cpp:29:14: error [unsupported-semantics]: verified function 'Loud::~Loud' $body: it throws at line 33, and '~Loud' is declared not to throw" \
    "destructor_try_block.cpp:48:13: error [kernel-rejection]: call-site precondition for 'Locked::~Locked -> Lock::~Lock' is not proven"

# SPEC: CLASS-005, CONTRACT-005
# A destructor's contract is stated in its class, and a definition outside it
# inherits that contract.
refuse destructor_out_of_line \
    "destructor_out_of_line.cpp:10:1: error [unsupported-semantics]: 'verified' is applied to a qualified declarator, which redeclares a function declared elsewhere"
