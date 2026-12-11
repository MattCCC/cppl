#!/usr/bin/env bash
# Verified destructors and the destructions they model that must be refused
# (SPEC.md CONTRACT-012, CLASS-005, STMT-008, DEFINEDBEHAVIOR-010).
#
# A local of a class whose destructor is verified is destroyed where its
# lifetime ends, at the end of its block and at every jump that leaves it, and
# each destruction owes the destructor's precondition and hands it each member.
# Each program here breaks that: an exit leaving the precondition unmet, a
# member left indeterminate until the object's end, and every destruction whose
# meaning the model does not follow: dispatched and member destructors, one an
# exception runs, a lifetime that does not end with a block, a destructor that
# may throw, and one that is not verified. Each must fail for its own reason,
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
# A virtual destructor may run in place of a base's, and a member's destructor
# runs after the body of its object's, so a local of its class is refused at
# that member.
refuse destructor_dispatched \
    "destructor_dispatched.cpp:9:22: error [unsupported-semantics]: verified destructor 'Virtual::~Virtual' is not verified by this implementation: it is virtual, so destroying an object through a base may run it in place of the base's destructor, and dispatched destruction is not modeled (SPEC.md CLASS-005, CLASS-016)" \
    "destructor_dispatched.cpp:24:14: error [unsupported-semantics]: verified destructor 'Outer::~Outer' is not verified by this implementation: destroying its object runs the destructor of its member 'inner' after its body, which is not modeled (SPEC.md CLASS-005)" \
    "destructor_dispatched.cpp:30:19: error [unsupported-semantics]: verified function 'outer_local' $body: local 'outer.inner' has type 'Inner', which is not modeled: it has a user-provided destructor, which runs where an object's lifetime ends and whose effects are not modeled (SPEC.md CLASS-015)"

# SPEC: CLASS-005, EXCEPT-001
# An exception leaving a local's scope runs its destructor, which is not
# modeled: neither a throw while it is alive nor a call that may end by one.
refuse destructor_exceptions \
    "destructor_exceptions.cpp:14:19: error [unsupported-semantics]: verified function 'thrown' $body: a throw while local 'lock' is alive would run its destructor as the exception leaves its scope, which is not modeled (SPEC.md CLASS-005, EXCEPT-001)" \
    "destructor_exceptions.cpp:37:19: error [unsupported-semantics]: verified function 'unverified_call' $body: it calls 'plain' at line 41 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)" \
    "destructor_exceptions.cpp:44:19: error [unsupported-semantics]: verified function 'throwing_call' $body: it calls 'throwing' at line 48 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"

# SPEC: CLASS-005, STMT-008
# A lifetime that does not end with a block, that an explicit destructor call
# ends early, or that ends with the array or the object holding it, is not one
# whose destruction is modeled.
scoped="is declared where its lifetime does not end with a block: the destructor 'Lock::~Lock' runs where it ends, which is modeled only for a local a statement of a block declares (SPEC.md CLASS-005)"
refuse destructor_scopes \
    "destructor_scopes.cpp:17:19: error [unsupported-semantics]: verified function 'selected' $body: local 'lock' $scoped" \
    "destructor_scopes.cpp:26:19: error [unsupported-semantics]: verified function 'counted' $body: local 'lock' $scoped" \
    "destructor_scopes.cpp:37:19: error [unsupported-semantics]: verified function 'kept' $body: local 'lock' has static storage and is not a constant: it keeps its value from one call to the next, and any code with access to it, another thread's included, may change it, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)" \
    "destructor_scopes.cpp:44:19: error [unsupported-semantics]: verified function 'temporary' $body: 'Lock' is not decomposed: it has a user-provided destructor, which runs where an object's lifetime ends and whose effects are not modeled (SPEC.md CLASS-015)" \
    "destructor_scopes.cpp:50:19: error [unsupported-semantics]: verified function 'ended_twice' $body: call does not resolve to an ordinary function" \
    "destructor_scopes.cpp:63:19: error [unsupported-semantics]: verified function 'arrayed' $body: local 'locks[0]' has type 'Lock', which is not modeled: it has a user-provided destructor, which runs where an object's lifetime ends and whose effects are not modeled (SPEC.md CLASS-015)" \
    "destructor_scopes.cpp:70:19: error [unsupported-semantics]: verified function 'held' $body: local 'holder.lock' has type 'Lock', which is not modeled: it has a user-provided destructor, which runs where an object's lifetime ends and whose effects are not modeled (SPEC.md CLASS-015)"

# SPEC: CLASS-005, CLASS-015, DEFINEDBEHAVIOR-026
# A destructor is declared not to throw, and one that is not verified runs code
# whose effects are not modeled.
refuse destructor_declarations \
    "destructor_declarations.cpp:11:19: error [unsupported-semantics]: verified function 'unverified_local' $body: local 'local' has type 'Unverified', which is not modeled: it has a user-provided destructor, which runs where an object's lifetime ends and whose effects are not modeled (SPEC.md CLASS-015)" \
    "destructor_declarations.cpp:25:14: error [unsupported-semantics]: verified function 'Calls::~Calls' $body: it calls 'plain' at line 28, which is not declared not to throw, and '~Calls' is declared not to throw" \
    "destructor_declarations.cpp:36:14: error [unsupported-semantics]: verified function 'Throws::~Throws' $body: it throws at line 40, and '~Throws' is declared not to throw"

# SPEC: CLASS-005, CONTRACT-005
# A destructor's contract is stated in its class, and a definition outside it
# inherits that contract.
refuse destructor_out_of_line \
    "destructor_out_of_line.cpp:10:1: error [unsupported-semantics]: 'verified' is applied to a qualified declarator, which redeclares a function declared elsewhere"
