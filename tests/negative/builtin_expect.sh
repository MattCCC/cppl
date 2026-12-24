#!/usr/bin/env bash
# SPEC: ARITH-019
#
# A call `__builtin_expect(e, c)` is the value of `e` only where `c` is an
# integer constant expression, because the call evaluates `c` too. Clang
# computes a value for many an expression that is none: `2147483647 + 1` and
# `1 << 40`, whose evaluation is undefined, and the right operand of a comma
# whose left one writes. Each of them was read as a hint and its evaluation left
# out of the proof. A constant expression may also do something else where the
# program runs it: ask where it is evaluated, allocate, call a function it does
# not name, make an object, round, or write in an order C++ leaves open. And a
# function of the program may overload the name `__builtin_expect` and return its
# second argument.
#
# Each reason has a fixture in `negative/builtin_expect/` and an accepted twin
# in `builtin_expect/`, the same program with the expectation repaired. What the
# accepted call means is `e2e/builtin_expect.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/builtin-expect.XXXXXX")

# Refuses the negative fixture `$1` with an error at each place, for the reason
# after it, and nowhere else, and produces no program.
refuse() {
    local name="$1" log="$run/$1.log" status=0 stated=0
    shift
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/builtin_expect/$name.cpp" -o "$run/$name" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/$name" ]; then
        echo "$name was accepted in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    while [ "$#" -gt 0 ]; do
        if ! grep -F "$name.cpp:$1: error [unsupported-semantics]: " "$log" | { grep -qF -- "$2" && cat > /dev/null; }; then
            echo "$name did not fail at $1 for the stated reason in $standard: $2" >&2
            cat "$log" >&2
            exit 1
        fi
        stated=$((stated + 1))
        shift 2
    done
    if [ "$(grep -c ': error \[' "$log")" -ne "$stated" ]; then
        echo "$name reported other errors than the $stated stated in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
}

# Accepts the twin `$1`, which runs.
accept() {
    if ! "$CPPL" "-std=$standard" "$FIXTURES/builtin_expect/$1.cpp" -o "$run/$1-twin" > "$run/$1-twin.log" 2>&1; then
        echo "the twin of $1 was refused in $standard" >&2
        cat "$run/$1-twin.log" >&2
        exit 1
    fi
    "$run/$1-twin"
}

# Checks the fixture `$2` and its twin in each of the standards `$1`.
pair() {
    local standards="$1" name="$2"
    shift 2
    for standard in $standards; do
        refuse "$name" "$@"
        accept "$name"
    done
}

not_constant="the second argument of '__builtin_expect' is not an integer constant expression, so evaluating it could have an effect or undefined behavior (SPEC.md ARITH-019)"
not_builtin="it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: '__builtin_expect'"

# The refusal of an expectation that is not followed, for the reason `$1`.
apart() {
    printf '%s' "the second argument of '__builtin_expect' is not shown to do in the call what it does in a constant expression: $1. Name a 'constexpr' variable that holds its value (SPEC.md ARITH-019)"
}

pointer=$(apart "it calls a function through a pointer or a conversion")
write=$(apart "it writes otherwise than by a statement that gives a local variable its value")
floating=$(apart "it computes in floating point, which may round otherwise there")

pair "c++17 c++26" overflow 6:32 "$not_constant" 12:32 "$not_constant" 18:32 "$not_constant" 25:32 "$not_constant"
pair "c++17 c++20 c++26" comma_write 10:44 "$not_constant" 17:32 "$not_constant"
pair "c++17 c++26" not_constant 11:32 "$not_constant" 17:32 "$not_constant" 21:44 "$not_constant"
pair "c++20 c++26" constant_evaluated \
    15:15 "$(apart "it calls 'is_constant_evaluated', which asks where it is evaluated")" \
    36:15 "$(apart "it calls 'is_constant_evaluated', which asks where it is evaluated")" \
    42:15 "$(apart "it calls '__builtin_constant_p', which asks where it is evaluated")" \
    48:15 "$(apart "it calls 'is_constant_evaluated', which asks where it is evaluated")"
pair "c++23 c++26" if_consteval 10:15 "$(apart "'if consteval' asks where it is evaluated")"
pair "c++20 c++26" allocation 10:15 "$(apart "'new' allocates, which may fail there")"
pair "c++20 c++26" virtual_call 20:15 \
    "$(apart "it calls 'Base::stated', which is virtual, so another function may run")"
pair "c++17 c++26" class_object 22:15 "$(apart "it makes an object of class type 'Built'")" \
    28:15 "$(apart "it makes an object of class type 'Listed'")" \
    34:15 "$(apart "it makes an object of class type 'Listed'")"
pair "c++17 c++26" default_argument 12:15 \
    "$(apart "it calls 'defaulted' with a default argument, which the call does not show")"
pair "c++17 c++26" no_definition \
    6:15 "$(apart "it calls 'declared', which this translation unit does not define")" \
    12:15 "$(apart "it calls '__builtin_expect', which this translation unit does not define")"
pair "c++17 c++26" through_pointer 22:15 "$pointer" 28:15 "$pointer" 34:15 "$pointer"
pair "c++17 c++26" nested_write 28:15 "$write" 34:15 "$write" 40:15 "$write"
pair "c++17 c++26" floating_point 6:15 "$floating" 12:15 "$floating" 18:15 "$floating"
pair "c++17 c++26" unfollowed_construct \
    8:15 "$(apart "it holds a construct that is not followed, 'CXXThrowExpr'")" \
    14:15 "$(apart "it holds a construct that is not followed, 'UnexposedExpr'")"
pair "c++17 c++26" overload 7:15 "$not_builtin"
echo 'no call took a hint whose evaluation the proof leaves out'
