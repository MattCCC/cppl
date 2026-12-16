#!/usr/bin/env bash
# What exception handlers may not let through in a verified body (SPEC.md 33,
# EXCEPT-001, Annex K.3; RFC 0031 MSP-020, MSP-022). A handler runs with what
# was written before the exception, never with what the statement that threw
# would have written, and only where its type may catch the exception; the
# locals of the `try` block are destroyed before it runs. What a handler
# reads that is not modeled, and an exception that would enter a handler from
# a state nothing lowered, are refused by name. Each program here must fail
# for its own reason, stated where it was written, in every supported
# standard, and none may be described as proven. The accepted twins are
# driven by `e2e/exception_handlers.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exception_handlers.XXXXXX")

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

# SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009, CLASS-020
# The handlers of a function-try-block belong to the function: what one returns,
# what it leaves in a referent, and the state in which it leaves the function's
# own by-value object to be destroyed are owed.
refuse function_try_blocks_claims \
    "function_try_blocks_claims.cpp:27:12: error [" \
    "return path 'swallowed path" \
    "function_try_blocks_claims.cpp:36:" \
    "return path 'unsettled path" \
    "call-site precondition for 'unreleased -> Lock::~Lock' is not proven"

# SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008, EXCEPTCONCUR-009
# The handler's parameter holds the value thrown, and the first handler
# naming its type catches it; a rethrow throws that value again. What the
# throwing statement would have written holds no fact in the handler, a lock
# released only on the normal route is destroyed held, one in the `try` block
# is destroyed where the exception leaves the statement, before the handler
# runs, and a `break` in a handler leaves the loop around the `try`.
refuse exception_handlers \
    "exception_handlers.cpp:35:16: error [proof-failure]: return path 'caught_wrong path 1' does not satisfy its contract" \
    "exception_handlers.cpp:49:16: error [proof-failure]: return path 'matched_first path 1' does not satisfy its contract" \
    "exception_handlers.cpp:63:16: error [kernel-rejection]: return path 'recovered_written path 2' does not satisfy its contract" \
    "exception_handlers.cpp:81:20: error [proof-failure]: return path 'rethrown_value path 1' does not satisfy its contract" \
    "exception_handlers.cpp:97:5: error [kernel-rejection]: call-site precondition for 'guarded_unreleased -> Lock::~Lock' is not proven" \
    "exception_handlers.cpp:105:9: error [kernel-rejection]: call-site precondition for 'scoped_held -> Lock::~Lock' is not proven" \
    "exception_handlers.cpp:127:12: error [kernel-rejection]: return path 'retried_unbounded path 2' does not satisfy its contract" \
    "exception_handlers.cpp:139:16: error [kernel-rejection]: return path 'paired_spoiled path 2' does not satisfy its contract" \
    "exception_handlers.cpp:143:19: $(body by_value "the handler at line 150 catches an object of type 'Lock' by value, which copies it by a constructor this implementation does not run; catch it by reference (SPEC.md EXCEPTCONCUR-008)")" \
    "exception_handlers.cpp:156:19: $(body read_reference "the handler at line 163 reads its parameter 'thrown' of type 'const unsigned int &', which is modeled only for an integer or a 'bool' caught by value, of a type stating no refinement (SPEC.md EXCEPTCONCUR-008)")" \
    "exception_handlers.cpp:169:19: $(body conditioned "it calls 'throwing' at line 173 inside the 'try' block at line 172, and that call is not shown not to end by an exception, which would enter a handler from a state only a statement's own exceptional continuation models (SPEC.md EXCEPTCONCUR-007, TRUST.md TCB-EXCEPT-003)")" \
    "exception_handlers.cpp:182:19: $(body unsafe_thrown "the unsafe block at $FIXTURES/exception_handlers.cpp:186 throws at line 188 inside the 'try' block at line 185, whose handlers it would enter from a state no statement lowered, which is not modeled (SPEC.md EXCEPTCONCUR-007)")" \
    "exception_handlers.cpp:197:19: $(body many_routes "more than 64 routes into the handlers of the 'try' statement at line 201 are not modeled")"
