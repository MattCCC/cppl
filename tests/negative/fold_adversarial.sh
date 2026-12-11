#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-004, EXPR-015, EXPR-022
#
# Folds over a pack, attacked (SPEC.md TEMPLATE-001, TEMPLATE-004, EXPR-015,
# EXPR-022). `fixtures/negative/fold_adv_refused.cpp` claims an unsigned sum
# never below its first element though it wraps, a fold of an `int` and an
# `unsigned` below 100 though a negative `int` converts to a large
# `unsigned`, and an empty `&&` fold false: each claim is refused at the
# specialization main makes. It divides by each element of an `&&` fold,
# multiplies two `int` elements each up to 100000 and shifts by counts up to
# 39: each operation is refused, at the element where it may fail. It writes
# no program and is described as proven nowhere. The counterparts are proven
# and run by `e2e/fold_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/fold-adversarial.XXXXXX")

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

# claim <line:column> <function>: the claim is refused at the specialization.
claim() {
    echo "fold_adv_refused.cpp:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}

# defined <line:column> <function> <reason>: the operation is not shown to have
# defined behavior.
defined() {
    echo "fold_adv_refused.cpp:$1: error [kernel-rejection]: an operation in verified function '$2' is not shown to have defined behavior: $3"
}

for standard in c++17 c++20; do
    # SPEC: TEMPLATE-001, TEMPLATE-004, EXPR-015, EXPR-022
    # Each claim and each operation is checked with the pack expanded.
    refuse fold_adv_refused "$standard" \
        "$(claim 18:13 wrapped_sum)" \
        "$(claim 26:13 mixed)" \
        "$(claim 33:30 empty_and)" \
        "$(defined 40:14 divided "division by zero: the divisor 'values...[0]' of '100 / values...[0]' ('unsigned int') is not shown to be nonzero")" \
        "$(defined 40:14 divided "division by zero: the divisor 'values...[1]' of '100 / values...[1]' ('unsigned int') is not shown to be nonzero")" \
        "$(defined 48:13 product "signed overflow: 'values...[0] * values...[1]' on the signed type 'int' is not shown to stay within 'int'")" \
        "$(defined 56:13 shifted "invalid shift count: the count 'counts...[0]' of 'base << counts...[0]' is not shown to be at least 0 and less than 32, the width of 'unsigned int'")" \
        "$(defined 56:13 shifted "invalid shift count: the count 'counts...[1]' of '(base << counts...[0]) << counts...[1]' is not shown to be at least 0 and less than 32, the width of 'unsigned int'")"
done

echo 'folds past their bounds are refused at the element where they fail'
