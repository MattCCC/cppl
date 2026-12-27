#!/usr/bin/env bash
# SPEC: CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063, CLASS-011, WORD-015, EXPR-022, CLASS-027, CLASS-036
# TRUST.md TCB-OPERATOR-001
#
# Member function calls written another way (`fixtures/operator_calls.cpp`): an
# overloaded subscript, a call operator and a conversion function of the
# program's own classes, each verified as the member call it runs -- on a
# parameter, a member object and the caller's own implicit object, with a
# default argument, writing its object, and run implicitly, by a cast and by a
# condition. In every supported standard each contract is proven with nothing
# unresolved and no assumption, the program prints what the contracts state,
# and the erased program, compiled by Clang alone, prints the same. Refusals
# are in negative/operator_calls.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/operator-calls.XXXXXX")

# fourth(1, 2) = 1 + 2 * 3, second(3, 4) = 3 + 4, third(1, 2) = 1 + 2 * 2;
# add_one(5, 2) = 5 + 2 + 1, add_both(5, 2) = 5 + 2 + 2, tallied(3, 4) = 3 + 4;
# the conversions of 6, 6 + 1, 6 widened, two reads and four in a loop; then the
# flags and shades of a set and an unset object.
expected=$'7 7 5\n8 9 7\n6 7 6 2 4\n1 0 1 0 1 0'

for standard in c++17 c++20 c++23 c++26; do
    # EXPR-022. Preserve the argument Clang supplies for each postfix
    # operator and keep the result separate from the receiver's new value.
    "$CPPL" "-std=$standard" "$FIXTURES/step_operators.cpp" -o "$run/step" \
        --cppl-trust-report "--cppl-emit-projection=$run/step.ii" > "$run/step.report"
    grep -Eq '^Function contracts proven: +7$' "$run/step.report"
    grep -Eq '^Call preconditions proven: +3$' "$run/step.report"
    grep -Eq '^Assumption-free claims: +7$' "$run/step.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/step.report"
    "$run/step"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/step.ii" -o "$run/step-erased"
    "$run/step-erased"

    # CONTRACTCOMP-012. The next receiver and each precondition see
    # the state produced by the preceding call.
    "$CPPL" "-std=$standard" "$FIXTURES/receiver_steps.cpp" -o "$run/chain" \
        --cppl-trust-report "--cppl-emit-projection=$run/chain.ii" > "$run/chain.report"
    grep -Eq '^Function contracts proven: +8$' "$run/chain.report"
    grep -Eq '^Call preconditions proven: +5$' "$run/chain.report"
    grep -Eq '^Assumption-free claims: +8$' "$run/chain.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/chain.report"
    "$run/chain"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/chain.ii" -o "$run/chain-erased"
    "$run/chain-erased"

    "$CPPL" "-std=$standard" "$FIXTURES/operator_calls.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +21' 'Unresolved obligations: +0' 'Trusted external axioms: +0' \
        'Trust-dependent claims: +0' 'Unsafe-dependent claims: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "operator_calls ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'operator_calls (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is the source with its contracts blanked: every
    # operator, conversion function and use of one stands as written.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    grep -q 'return p\[3u\];' "$run/runtime.cpp"
    grep -q 'return a(x);' "$run/runtime.cpp"
    grep -q 'operator unsigned() const' "$run/runtime.cpp"
    grep -q 'explicit *operator bool() const' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi

    "$CPPL" "-std=$standard" "$FIXTURES/record_operators.cpp" -o "$run/record" \
        --cppl-trust-report "--cppl-emit-projection=$run/record.cpp" > "$run/record-report"
    for line in 'Function contracts proven: +8' 'Call preconditions proven: +2' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Trust-dependent claims: +0' 'Unsafe-dependent claims: +0'; do
        grep -Eq "^$line\$" "$run/record-report"
    done
    grep -Fq 'return (a + a).value;' "$run/record.cpp"
    "$run/record"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/record.cpp" -o "$run/erased-record"
    "$run/erased-record"
done

echo 'subscripts, call operators and conversion functions are proven as member calls, and the erased program agrees'
