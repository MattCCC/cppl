#!/usr/bin/env bash
# What a checked arithmetic builtin cannot let through (SPEC.md 29.8, ARITH-015,
# ARITH-016, ARITH-017).
#
# `overflow_builtins_claims` makes, for each function of
# `fixtures/overflow_builtins.cpp` (driven by `e2e/overflow_builtins.sh`), one
# claim past what the builtin computes: the stored value read where the flag
# may be true, the flag read backwards, a bound one step past the wrapped
# value, and the stored value read with no flag at all. Each is refused at its
# own line with the counterexample that falsifies it. `overflow_builtins_refusals`
# uses, one function each, every form this implementation does not model: an
# object that is not a local or a parameter, a pointer or a member as the third
# argument, a local whose address is taken elsewhere, a call on some paths only,
# an operand wider than the object, a volatile, static or `bool` object, a read
# C++ does not order against the store, and a typed variant. Each is refused by
# name. `overflow_builtins_ill_formed` holds what Clang itself refuses. Every
# error is pinned: a unit refused for more reasons than its cases state is
# refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/overflow-builtins.XXXXXX")" && pwd)

refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status in $standard, not a refusal" >&2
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
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

claims=overflow_builtins_claims.cpp
refusals=overflow_builtins_refusals.cpp
unstated='has a body this implementation cannot state as a value'

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: ARITH-015
    refuse overflow_builtins_claims "$standard" \
        "$claims:11:5: error [kernel-rejection]: return path 'checked_sum path 1' does not satisfy its contract" \
        "$claims:11:5: note: counterexample: the goal is false when a = 1, b = 9223372036854775807, sum = 0" \
        "$claims:17:5: error [kernel-rejection]: return path 'add_checked path 1' does not satisfy its contract" \
        "$claims:17:5: note: counterexample: the goal is false when left = 1, right = 9223372036854775807, sum = 0" \
        "$claims:25:16: error [proof-failure]: return path 'difference_or path 1' does not satisfy its contract" \
        "$claims:21:5: error [proof-failure]: verified function 'difference_or' does not satisfy its contract" \
        "$claims:21:5: note: counterexample: the goal is false when a = 0, b = -2147483648, fallback = 0" \
        "$claims:35:16: error [proof-failure]: return path 'product_or_zero path 2' does not satisfy its contract" \
        "$claims:31:5: error [proof-failure]: verified function 'product_or_zero' does not satisfy its contract" \
        "$claims:31:5: note: counterexample: the goal is false when a = 2, b = -9223372036854775808" \
        "$claims:45:16: error [proof-failure]: return path 'bounded_sum path 1' does not satisfy its contract" \
        "$claims:45:16: error [proof-failure]: return path 'bounded_sum path 2' does not satisfy its contract" \
        "$claims:41:5: error [proof-failure]: verified function 'bounded_sum' does not satisfy its contract" \
        "$claims:41:5: note: counterexample: the goal is false when a = 0, b = 0, limit = -2" \
        "$claims:56:16: error [proof-failure]: return path 'wrapped_product path 1' does not satisfy its contract" \
        "$claims:58:12: error [proof-failure]: return path 'wrapped_product path 2' does not satisfy its contract" \
        "$claims:51:5: error [proof-failure]: verified function 'wrapped_product' does not satisfy its contract" \
        "$claims:51:5: note: counterexample: the goal is false when a = 4294967295, b = 2" \
        "$claims:66:12: error [proof-failure]: verified function 'wrapped_difference' does not satisfy its contract" \
        "$claims:66:12: note: counterexample: the goal is false when a = 0, b = 1" \
        "$claims:73:12: error [proof-failure]: verified function 'overflow_of' does not satisfy its contract" \
        "$claims:73:12: note: counterexample: the goal is false when a = 1, b = 4294967295" \
        "$claims:83:12: error [proof-failure]: return path 'promoted_sum path 2' does not satisfy its contract" \
        "$claims:77:5: error [proof-failure]: verified function 'promoted_sum' does not satisfy its contract" \
        "$claims:77:5: note: counterexample: the goal is false when a = 32767, b = 32767" \
        "$claims:91:16: error [proof-failure]: return path 'accumulated path 1' does not satisfy its contract" \
        "$claims:87:5: error [proof-failure]: verified function 'accumulated' does not satisfy its contract" \
        "$claims:87:5: note: counterexample: the goal is false when total = 1, step = 9223372036854775807" \
        "$claims:103:12: error [proof-failure]: verified function 'unchecked_sum' does not satisfy its contract" \
        "$claims:103:12: note: counterexample: the goal is false when a = 1, b = 9223372036854775807" \
        "$claims:116:20: error [kernel-rejection]: return path 'checked_total path 1' does not satisfy its contract" \
        "$claims:127:5: error [kernel-rejection]: return path 'overflow_cause path 1' does not satisfy its contract" \
        "$claims:127:5: note: counterexample: the goal is false when left = -1, right = -9223372036854775808, sum = 0" \
        "$claims:135:5: error [kernel-rejection]: return path 'signed_byte_past path 1' does not satisfy its contract" \
        "$claims:135:5: note: counterexample: the goal is false when a = 8, b = 16, v = 0" \
        "$claims:142:5: error [kernel-rejection]: return path 'unsigned_byte_past path 1' does not satisfy its contract" \
        "$claims:142:5: note: counterexample: the goal is false when a = 16, b = 16, v = 0" \
        "$claims:149:5: error [kernel-rejection]: return path 'oversized path 1' does not satisfy its contract" \
        "$claims:149:5: note: counterexample: the goal is false when a = 2, b = 4294967295, v = 0"
done

# SPEC: ARITH-016, ARITH-017, CONSTRUCT-022, EXPR-002, EXPR-015
refuse overflow_builtins_refusals c++20 \
    "$refusals:11:15: error [unsupported-semantics]: verified function 'into_global' $unstated: '__builtin_add_overflow' writes 'running_total', which is not a local or a parameter of this function; only those are modeled (SPEC.md ARITH-016)" \
    "$refusals:15:15: error [unsupported-semantics]: verified function 'into_member' $unstated: the third argument of '__builtin_add_overflow' is modeled only as '&x' for a local or a reference parameter 'x' it writes (SPEC.md ARITH-016)" \
    "$refusals:19:15: error [unsupported-semantics]: verified function 'through_pointer' $unstated: the third argument of '__builtin_add_overflow' is modeled only as '&x' for a local or a reference parameter 'x' it writes (SPEC.md ARITH-016)" \
    "$refusals:23:15: error [unsupported-semantics]: verified function 'aliased' $unstated: local 'alias' has type 'long *', which is not modeled" \
    "$refusals:30:15: error [unsupported-semantics]: verified function 'in_arm' $unstated: a call of '__builtin_add_overflow' in an operand C++ evaluates only on some paths" \
    "$refusals:35:15: error [unsupported-semantics]: verified function 'on_some_paths' $unstated: a call of '__builtin_add_overflow' in an operand C++ evaluates only on some paths" \
    "$refusals:40:15: error [unsupported-semantics]: verified function 'narrowing' $unstated: an operand of '__builtin_add_overflow' of type 'long' holds values the type of the object it writes does not" \
    "$refusals:45:15: error [unsupported-semantics]: verified function 'into_volatile' $unstated: local 'sum' has type 'volatile int', which is not modeled" \
    "$refusals:50:15: error [unsupported-semantics]: verified function 'into_static' $unstated: local 'sum' has static storage and is not a constant" \
    "$refusals:55:15: error [unsupported-semantics]: verified function 'unsequenced' $unstated: a side effect inside this expression writes storage the same expression also reads or writes" \
    "$refusals:60:15: error [unsupported-semantics]: verified function 'into_bool' $unstated: '__builtin_add_overflow' writes 'sum' of type 'bool', which is not a signed or unsigned integer type it is modeled at (SPEC.md ARITH-016)" \
    "$refusals:65:15: error [unsupported-semantics]: verified function 'typed_variant' $unstated: operator '&' is not modeled" \
    "$refusals:76:15: error [unsupported-semantics]: verified function 'ordinary_call' $unstated: operator '&' is not modeled" \
    "$refusals:80:15: error [unsupported-semantics]: verified function 'variadic_call' $unstated: operator '&' is not modeled"

# SPEC: ARITH-016
refuse overflow_builtins_ill_formed c++20 \
    "overflow_builtins_ill_formed.cpp:10:41: error [cpp-semantic]: result argument to overflow builtin must be a pointer to a non-const integer type ('Level *' invalid)" \
    "overflow_builtins_ill_formed.cpp:15:35: error [cpp-semantic]: operand argument to overflow builtin must be an integer type ('double' invalid)"
echo 'checked arithmetic builtins refused where a claim goes past them or a form is not modeled'
