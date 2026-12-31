#!/usr/bin/env bash
# What `throw` on a verified path cannot let through (SPEC.md 33, EXCEPT-001,
# Annex K). A path that throws owes no postcondition, but every other path
# still does, the thrown value's evaluation owes its own obligations, and
# whatever is not modeled -- unbound rethrows, unordered operands,
# unmodeled exception objects, a pure body that throws -- is refused. The
# accepted twin is `fixtures/exceptions.cpp`, driven by `e2e/exceptions.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptions.XXXXXX")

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
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}

# SPEC: EXCEPT-001, STMT-009, COVERAGE-042, INTERACT-034
# Every path that returns owes the postcondition, whatever other paths throw,
# and a loop path that continues owes the invariant.
refuse throws_returning_path_wrong \
    "throws_returning_path_wrong.cpp:11:12: error [kernel-rejection]: return path 'positive path 1' does not satisfy its contract"
refuse throws_loop_invariant \
    "throws_loop_invariant.cpp:9:5: error [kernel-rejection]: loop invariant 'counted loop at line 9 invariant 1' is not preserved by an iteration"

# SPEC: EXCEPTCONCUR-001, ARITH-006
# The thrown value is evaluated before the exception exists.
refuse throws_overflowing_value \
    "throws_overflowing_value.cpp:8:15: error [kernel-rejection]: an operation in verified function 'successor' is not shown to have defined behavior: signed overflow: 'x + 1' on the signed type 'int' is not shown to stay within 'int'"

# SPEC: EXCEPT-001
# `ensures` describes normal return only, so a body that never returns
# normally and owes nothing else is refused rather than claimed with nothing
# proven.
refuse throws_never_returns \
    "throws_never_returns.cpp:4:14: error [unsupported-semantics]: verified function 'failing' cannot be stated to the formal core: no path of this body returns normally"

# SPEC: EXCEPTCONCUR-009
# A handler that catches the exception runs, and what it returns owes the
# postcondition (Annex K.3).
refuse throws_in_try \
    "throws_in_try.cpp:11:16: error [proof-failure]: return path 'checked path 1' does not satisfy its contract"

# SPEC: INTERACT-033
# What is not modeled is refused where it is written.
refuse throws_rethrow \
    "throws_rethrow.cpp:4:14: $(body rethrown "a rethrow 'throw;' is not modeled")"
# SPEC: EXCEPT-001, EXCEPT-002, EXCEPTCONCUR-001, EXCEPTCONCUR-008, CONSTRUCT-103
refuse throws_in_expression \
    "return path 'checked path" \
    "an operation in verified function 'overflow' is not shown to have defined behavior: signed overflow" \
    "return path 'wrong_handler path" \
    "call-site precondition for 'still_held -> Lock::~Lock' is not proven" \
    "an operation in verified function 'sibling' is not shown to have defined behavior" \
    "an operation in verified function 'discarded' is not shown to have defined behavior" \
    "return path 'reenter path" \
    "return path 'allocating path 7'" \
    "return path 'calls_escaping path" \
    "$(body lifetime "a throwing expression requires unmodeled temporary destruction")" \
    "$(body unordered "a 'throw' inside this expression cannot be sequenced")" \
    "$(body wrong_type "it throws at line")" \
    "$(body thrown_by_handler "it throws at line")" \
    "$(body wrong_specification "it throws at line")"
# SPEC: EXCEPTCONCUR-007, EXCEPTCONCUR-008
# A library exception whose construction allocates may be replaced by
# `std::bad_alloc`, whose handler is then reached by the constructor's failure
# and by the replacement, a route each.
refuse throws_replaced_by_library \
    "throws_replaced_by_library.cpp:18:16: error [kernel-rejection]: return path 'replaced path 1' does not satisfy its contract" \
    "throws_replaced_by_library.cpp:18:16: error [kernel-rejection]: return path 'replaced path 2' does not satisfy its contract"
# SPEC: EXCEPTCONCUR-001, UB-001
# The operand beside the one that throws may run first, so it is owed once,
# before either is chosen: with no route to suppose, not once on each route
# with what that route supposes.
"$CPPL" prove -std=c++20 "$FIXTURES/throws_in_expression.cpp" > "$run/sibling.report" 2> /dev/null || true
if ! grep -qF "contract of 'sibling': UNRESOLVED, 1 of 2 obligations proven" "$run/sibling.report"; then
    echo "the operand beside a throw is not owed once, before the route is chosen" >&2
    grep -F "'sibling" "$run/sibling.report" >&2 || true
    exit 1
fi
refuse throws_unmodeled_object \
    "throws_unmodeled_object.cpp:9:14: $(body checked "the value this 'throw' throws is not modeled")"

# SPEC: INTERACT-035
# A pure function is a definition, and a path that throws has no value.
refuse throws_in_pure \
    "throws_in_pure.cpp:11:13: error [unsupported-semantics]: law 'magnitude_of_zero' cannot be stated to the formal core: 'magnitude' is not available to the formal core as a definition"

echo 'throw refused at every boundary'
