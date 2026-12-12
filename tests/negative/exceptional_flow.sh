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
# shown not to end by an exception: calling `grow` while a local whose
# destructor would then run is alive, calling `filled` from a constructor, and
# running `push_back` in one, are each refused.
refuse throwing_library_callee \
    "throwing_library_callee.cpp:29:19: $(body guarded "it calls 'grow' at line 33 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)")" \
    "throwing_library_callee.cpp:49:23: $(body Counter::Counter "it calls 'filled', which may end by an exception that would escape the construction; an exception escaping a constructor is not modeled (SPEC.md CLASS-004, EXCEPT-001)")" \
    "throwing_library_callee.cpp:59:23: $(body Direct::Direct "it calls 'std::vector::push_back' at line 64, which may end by an exception that would escape the construction; an exception escaping a constructor is not modeled (SPEC.md CLASS-004, EXCEPT-001)")"
