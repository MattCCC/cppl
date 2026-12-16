#!/usr/bin/env bash
# What exceptional control flow may not let through in a verified body
# (SPEC.md 33, EXCEPT-001, EXCEPTCONCUR-002, Annex K; RFC 0031 MSP-019,
# MSP-020, MSP-022, MSP-055). Whether a call may end by an exception is read
# from what C++ declares of everything it runs, a standard-library operation's
# included, never from a summary of its value: a function that runs one not
# declared not to throw is not shown not to end by an exception. Each program
# here must fail for its own reason, stated where it was written, in every
# supported standard, and none may be described as proven. The accepted twins
# are driven by `e2e/exceptional_flow.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptional_flow.XXXXXX")

refuse() {
    local name="$1"
    shift
    local standard
    for standard in c++17 c++20 c++23; do
        local status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name.$standard" \
            > "$run/$name.$standard.log" 2>&1 || status=$?

        if [ "$status" -eq 0 ]; then
            echo "$name was accepted ($standard)" >&2
            cat "$run/$name.$standard.log" >&2
            exit 1
        fi
        if [ -e "$run/$name.$standard" ]; then
            echo "a program was produced for $name ($standard)" >&2
            exit 1
        fi
        if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.$standard.log"; then
            echo "$name was described as proven ($standard)" >&2
            cat "$run/$name.$standard.log" >&2
            exit 1
        fi
        local diagnostic
        for diagnostic in "$@"; do
            if ! grep -qF -- "$diagnostic" "$run/$name.$standard.log"; then
                echo "$name did not fail for the stated reason ($standard): $diagnostic" >&2
                cat "$run/$name.$standard.log" >&2
                exit 1
            fi
        done
    done
}

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}

# SPEC: EXCEPT-001, EXCEPTCONCUR-002, CLASS-004, CLASS-005
# `push_back` may throw, so neither `grow`, which runs it, nor `filled` is
# shown not to end by an exception: calling `grow` while a lock holding 1 is
# alive runs the lock's destructor where its precondition fails (Annex K.2),
# and so does running `push_back` in a constructor whose lock holds 1; calling
# `filled` in a mem-initializer after the lock's is refused by name.
refuse throwing_library_callee \
    "throwing_library_callee.cpp:33:5: error [kernel-rejection]: call-site precondition for 'guarded -> Lock::~Lock' is not proven" \
    "throwing_library_callee.cpp:50:23: $(body Counter::Counter "it calls 'filled' at line 52 where an earlier base or member of the object it constructs may already be initialized, and that call is not shown not to end by an exception, which would run that object's destructor where nothing shows what it is handed; evaluate it in an earlier statement (SPEC.md CLASS-005, CLASS-020, TRUST.md TCB-EXCEPT-003)")" \
    "throwing_library_callee.cpp:66:9: error [kernel-rejection]: call-site precondition for 'Direct::Direct -> Lock::~Lock' is not proven"

# SPEC: CLASS-005, EXCEPT-001
# Each destructor an exception runs owes its precondition at what its object
# holds where the exception is thrown (Annex K.2): a lock held across a call
# that may throw or at a `throw`, written by a callee that may throw before it
# writes it back, held by an earlier declarator of the same declaration, or
# held in a loop; and a postcondition of the callee, which holds only where it
# returns, is no fact there. A call in a condition stays refused by name.
unwound() {
    echo "exceptional_unwinding.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> $3' is not proven"
}
refuse exceptional_unwinding \
    "$(unwound 64:5 held_across Lock::~Lock)" \
    "$(unwound 74:9 thrown_while_held Lock::~Lock)" \
    "$(unwound 84:5 released_by_callee Lock::~Lock)" \
    "$(unwound 92:5 spoiled Lock::~Lock)" \
    "$(unwound 102:9 inner_held Count::~Count)" \
    "$(unwound 111:21 paired_held Lock::~Lock)" \
    "$(unwound 120:5 returned_held Lock::~Lock)" \
    "$(unwound 131:9 looped_held Lock::~Lock)" \
    "exceptional_unwinding.cpp:136:19: $(body conditioned "it calls 'throwing' at line 140 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)")"
