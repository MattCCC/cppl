#!/usr/bin/env bash
# Exception handlers in verified bodies (SPEC.md 33, EXCEPT-001, Annex K.3;
# RFC 0031 MSP-020, MSP-022). An exception thrown inside a `try` block, by a
# `throw` or by a call that may end by one, leaves every block inside it, each
# local those declared destroyed, and enters the first handler whose type
# catches it, with what was written before the exception; one whose type
# cannot catch it is passed, and a rethrow throws the caught exception again.
# In every supported standard each contract is proven with nothing
# unresolved, and the program runs as written. The refused twins are in
# `negative/exception_handlers.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exception_handlers.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008, EXCEPTCONCUR-009
    "$CPPL" "-std=$standard" "$FIXTURES/exception_handlers.cpp" -o "$run/handlers_$standard" \
        --cppl-trust-report > "$run/handlers_$standard.report"
    for line in 'Function contracts proven: +10' ' +partial correctness only: +0' 'Call preconditions proven: +4' \
        'Loop invariants proven: +7' 'Loop measures proven: +3' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/handlers_$standard.report"; then
            echo "exception_handlers ($standard) does not report '$line'" >&2
            cat "$run/handlers_$standard.report" >&2
            exit 1
        fi
    done
    for claim in Lock::~Lock throwing caught matched recovered rethrown guarded scoped retried paired_handled; do
        grep -q "contract of $claim (" "$run/handlers_$standard.report"
    done
    output=$("$run/handlers_$standard")
    if [ "$output" != "82" ]; then
        echo "exception_handlers ($standard) printed '$output'" >&2
        exit 1
    fi

    # SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009
    # The body of a function that is no constructor and no destructor may be a
    # function-try-block, whose handlers are part of it.
    "$CPPL" "-std=$standard" "$FIXTURES/function_try_blocks.cpp" -o "$run/blocks_$standard" \
        --cppl-trust-report > "$run/blocks_$standard.report"
    for line in 'Function contracts proven: +9' ' +partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/blocks_$standard.report"; then
            echo "function_try_blocks ($standard) does not report '$line'" >&2
            cat "$run/blocks_$standard.report" >&2
            exit 1
        fi
    done
    output=$("$run/blocks_$standard")
    expected=$(printf '3 8\n5 0\n4 7\n5 9\n6 0 8\n4 0')
    if [ "$output" != "$expected" ]; then
        echo "function_try_blocks ($standard) printed '$output'" >&2
        exit 1
    fi
done
