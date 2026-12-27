#!/usr/bin/env bash
# Exceptional control flow in verified bodies (SPEC.md 33, EXCEPT-001,
# EXCEPTCONCUR-002, Annex K; RFC 0031 MSP-019, MSP-020, MSP-022, MSP-055).
# Whether a call may end by an exception is read from what C++ declares of
# everything it runs: a verified function whose every standard-library
# operation is declared not to throw is shown not to end by one, and may be
# called while a local whose destructor the body runs is alive. An exception
# leaving such a local's scope runs its destructor, proven where it runs. In
# every supported standard each contract is proven with nothing unresolved,
# and the program runs as written. The refused twins are in
# `negative/exceptional_flow.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptional_flow.XXXXXX")

# SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009, ERASE-003
# A throw bypasses ordinary successors on precisely the throwing path.
printf '%s\n' 'verified unsigned skip_write(unsigned x) ensures (result == x) {
    try {
        throw 1;
        x = 9u;
    } catch (int) {
    }
    return x;
}
verified unsigned split_tail(bool b) ensures (result == (b ? 6u : 7u)) {
    unsigned x = 2u;
    try {
        if (b) {
            x = 6u;
            throw 1;
            x = 8u;
        }
        x = 7u;
    } catch (int) {
    }
    return x;
}
int main() { return skip_write(4u) == 4u && split_tail(true) == 6u && split_tail(false) == 7u ? 0 : 1; }' > "$run/throw.cpp"

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/throw.cpp" -o "$run/throw" --cppl-trust-report \
        "--cppl-emit-projection=$run/erased.cpp" > "$run/throw.report"
    grep -Eq '^Assumption-free claims: +2$' "$run/throw.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/throw.report"
    grep -Fq 'x = 9u;' "$run/erased.cpp"
    "$run/throw"
    "$4" "-std=$standard" -x c++-cpp-output "$run/erased.cpp" -o "$run/erased"
    "$run/erased"

    # SPEC: EXCEPT-001, EXCEPTCONCUR-002, CLASS-005
    "$CPPL" "-std=$standard" "$FIXTURES/nonthrowing_library_callee.cpp" -o "$run/library_$standard" \
        --cppl-trust-report > "$run/library_$standard.report"
    for line in 'Function contracts proven: +5' 'Call preconditions proven: +2' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/library_$standard.report"; then
            echo "nonthrowing_library_callee ($standard) does not report '$line'" >&2
            cat "$run/library_$standard.report" >&2
            exit 1
        fi
    done
    for claim in Lock::~Lock counted emptied guarded_count guarded_clear; do
        grep -q "contract of $claim (" "$run/library_$standard.report"
    done
    output=$("$run/library_$standard")
    if [ "$output" != "3 0" ]; then
        echo "nonthrowing_library_callee ($standard) printed '$output'" >&2
        exit 1
    fi

    # SPEC: CLASS-005, EXCEPT-001, EXCEPTCONCUR-001
    # An exception leaving a lock's scope, by a `throw` or a call that may end
    # by one, runs its destructor, and each such run is proven at the values
    # the lock holds there; a call shown not to throw has no such run (Annex
    # K.2). The program throws twice, and each exception is caught in `main`.
    "$CPPL" "-std=$standard" "$FIXTURES/exceptional_unwinding.cpp" -o "$run/unwinding_$standard" \
        --cppl-trust-report > "$run/unwinding_$standard.report"
    for line in 'Function contracts proven: +11' 'Call preconditions proven: +18' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/unwinding_$standard.report"; then
            echo "exceptional_unwinding ($standard) does not report '$line'" >&2
            cat "$run/unwinding_$standard.report" >&2
            exit 1
        fi
    done
    for claim in Lock::~Lock Count::~Count thrown thrown_standard released held_across_safe nested looped paired; do
        grep -q "contract of $claim (" "$run/unwinding_$standard.report"
    done
    output=$("$run/unwinding_$standard")
    if [ "$output" != "18 2" ]; then
        echo "exceptional_unwinding ($standard) printed '$output'" >&2
        exit 1
    fi
done
