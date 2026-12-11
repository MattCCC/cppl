#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-020, COVERAGE-040, STMT-002, STMT-003
#
# A label on an expression statement or after a `return`, and side effects in
# an `if` or `switch` condition variable's initializer, attacked. Each
# program either holds effects C++ leaves unsequenced under such a label or in
# such an initializer, or claims what holds only if the path through a
# `return` reached the label after it, a `goto` did not skip the write before
# its label, or the condition variable's initializer left its operands as it
# found them. Each is refused with its exact diagnostics, writes no program
# and is never described as proven. The true claims of the same bodies are
# proven, hold when the program runs, and hold again when its erased program
# is built by Clang alone.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/labels-conditions-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <standards> <name> <diagnostic>...: the program on standard input,
# refused in each standard with every diagnostic.
refuse() {
    local standards="$1" name="$2"
    shift 2
    {
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in $standards; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

# SPEC: EXPR-002, COVERAGE-040
# Effects C++ leaves unsequenced, under a label or in a condition variable's
# initializer. Each claim is what a Clang build of the body prints.

# `x = x++ + x` under a label a `goto` reaches: the increment and the read of
# `x` are unsequenced.
refuse "c++14 c++17 c++20" label_unsequenced \
    "verified function 'label_unsequenced' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_unsequenced(unsigned x)
    expects (x < 8u)
    ensures (result == x + x + 1u)
{
    if (x > 3u) {
        goto bump;
    }
bump:
    x = x++ + x;
    return x;
}
CPP

# The same statement under a label no `goto` names.
refuse "c++14 c++17 c++20" label_unsequenced_plain \
    "verified function 'label_unsequenced_plain' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_unsequenced_plain(unsigned x)
    expects (x < 8u)
    ensures (result == x + x + 1u)
{
bump:
    x = x++ + x;
    return x;
}
CPP

# Two increments of `x` under a label.
refuse "c++14 c++17 c++20" label_two_increments \
    "verified function 'label_two_increments' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_two_increments(unsigned x)
    expects (x < 8u)
    ensures (result == x + x + 1u)
{
    if (x > 3u) {
        goto bump;
    }
bump:
    x = x++ + x++;
    return x;
}
CPP

# `add(x++, x)` after a label: the arguments are unsequenced before C++17 and
# indeterminately sequenced from it.
refuse "c++14 c++17 c++20" label_call_args \
    "verified function 'label_call_args' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned add(unsigned p, unsigned q)
    expects (p < 1000u && q < 1000u)
    ensures (result == p + q)
{
    return p + q;
}

verified unsigned label_call_args(unsigned x)
    expects (x < 8u)
    ensures (result == x + x + 1u)
{
    if (x > 3u) {
        goto put;
    }
put:
    return add(x++, x);
}
CPP

# `return x++ + x;` under a label.
refuse "c++14 c++17 c++20" label_return_unsequenced \
    "verified function 'label_return_unsequenced' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_return_unsequenced(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + x + 1u : x + x + 3u))
{
    if (x > 3u) {
        goto put;
    }
    x = x + 1u;
put:
    return x++ + x;
}
CPP

# A declaration under a label whose initializer is `x++ + x`.
refuse "c++14 c++17 c++20" label_declaration_unsequenced \
    "verified function 'label_declaration_unsequenced' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_declaration_unsequenced(unsigned x)
    expects (x < 8u)
    ensures (result == x + x + 1u)
{
    if (x > 3u) {
        goto decl;
    }
decl:
    unsigned y = x++ + x;
    return y;
}
CPP

# `a[i] = i++` under a label: before C++17 the index read and the increment
# are unsequenced.
refuse "c++14" label_index_cxx14 \
    "verified function 'label_index_cxx14' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_index_cxx14(unsigned x)
    expects (x < 8u)
    ensures (result == x % 4u + 1u)
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (x > 3u) {
        goto put;
    }
put:
    a[i] = i++;
    return i;
}
CPP

# `x = x++` under a label, unsequenced before C++17.
refuse "c++14" label_self_postfix_cxx14 \
    "verified function 'label_self_postfix' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned label_self_postfix(unsigned x)
    expects (x < 8u)
    ensures (result == x)
{
    if (x > 3u) {
        goto put;
    }
put:
    x = x++;
    return x;
}
CPP

# An `if` condition variable initialized by `x++ + x`.
refuse "c++14 c++17 c++20" if_unsequenced \
    "verified function 'if_unsequenced' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned if_unsequenced(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 1u : x + x + 1u))
{
    if (unsigned v = x++ + x) {
        return v;
    }
    return 100u;
}
CPP

# A `switch` condition variable initialized by `x++ + x`.
refuse "c++14 c++17 c++20" switch_unsequenced \
    "verified function 'switch_unsequenced' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned switch_unsequenced(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 50u : x + x + 1u))
{
    switch (unsigned v = x++ + x) {
    case 1u:
        return 50u;
    default:
        return v;
    }
}
CPP

# An `if` condition variable initialized by `x++ + x++`.
refuse "c++14 c++17 c++20" if_two_increments \
    "verified function 'if_two_increments' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned if_two_increments(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 2u : x + x + 1u + x + 2u))
{
    if (unsigned v = x++ + x++) {
        return v + x;
    }
    return x;
}
CPP

# An `if` condition variable initialized by `a[i] = i++`, unsequenced before
# C++17.
refuse "c++14" if_index_cxx14 \
    "verified function 'if_index_cxx14' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" <<'CPP'
verified unsigned if_index_cxx14(unsigned x)
    expects (x < 8u)
    ensures (result == x % 4u + 1u)
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (unsigned v = (a[i] = i++)) {
        return v + i;
    }
    return i;
}
CPP

# SPEC: EXPR-020, COVERAGE-040, STMT-002, STMT-003
# Claims false for some value the precondition allows, refused in C++17 and
# C++20.

# `a[i] = i++` under a label from C++17: the increment comes before the index
# is read.
refuse "c++17 c++20" label_index_cxx17 \
    "return path 'label_index_cxx17 path 1' does not satisfy its contract" \
    "return path 'label_index_cxx17 path 2' does not satisfy its contract" <<'CPP'
verified unsigned label_index_cxx17(unsigned x)
    expects (x < 8u)
    ensures (result == x % 4u)
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (x > 3u) {
        goto put;
    }
put:
    a[i] = i++;
    return i;
}
CPP

# `x = x++` under a label from C++17: the assignment's value is the old `x`.
refuse "c++17 c++20" label_self_postfix \
    "return path 'label_self_postfix path 1' does not satisfy its contract" \
    "return path 'label_self_postfix path 2' does not satisfy its contract" \
    "verified function 'label_self_postfix' does not satisfy its contract" <<'CPP'
verified unsigned label_self_postfix(unsigned x)
    expects (x < 8u)
    ensures (result == x + 1u)
{
    if (x > 3u) {
        goto put;
    }
put:
    x = x++;
    return x;
}
CPP

# A comma operator under a label a `goto` skips a write to reach.
refuse "c++17 c++20" label_comma \
    "return path 'label_comma path 1' does not satisfy its contract" \
    "verified function 'label_comma' does not satisfy its contract" <<'CPP'
verified unsigned label_comma(unsigned x)
    expects (x < 8u)
    ensures (result == x + 6u)
{
    unsigned y = 0u;
    if (x > 3u) {
        goto put;
    }
    y = 5u;
put:
    y = (x++, x + y);
    return y;
}
CPP

# A declaration under a label whose initializer increments `x`.
refuse "c++17 c++20" label_declaration \
    "return path 'label_declaration path 1' does not satisfy its contract" \
    "return path 'label_declaration path 2' does not satisfy its contract" \
    "verified function 'label_declaration' does not satisfy its contract" <<'CPP'
verified unsigned label_declaration(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + x + 1u : x + x + 21u))
{
    if (x > 3u) {
        goto decl;
    }
    x = x + 10u;
decl:
    unsigned y = x++ + 1u;
    return y + x;
}
CPP

# A label after a `return`, reached only by a `goto`: the path through the
# `return` is not the label's.
refuse "c++17 c++20" after_return_fall \
    "return path 'after_return_fall path 2' does not satisfy its contract" \
    "verified function 'after_return_fall' does not satisfy its contract" <<'CPP'
verified unsigned after_return_fall(unsigned x)
    expects (x < 8u)
    ensures (result == x + 1u)
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    x++;
    return x;
}
CPP

# The same, claimed as if the `goto` were never taken.
refuse "c++17 c++20" after_return_fall_2 \
    "return path 'after_return_fall path 1' does not satisfy its contract" \
    "verified function 'after_return_fall' does not satisfy its contract" <<'CPP'
verified unsigned after_return_fall(unsigned x)
    expects (x < 8u)
    ensures (result == 1u)
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    x++;
    return x;
}
CPP

# Statements after a labelled `return` never run.
refuse "c++17 c++20" after_return_unreachable_tail \
    "return path 'after_return_unreachable_tail path 1' does not satisfy its contract" \
    "return path 'after_return_unreachable_tail path 2' does not satisfy its contract" \
    "verified function 'after_return_unreachable_tail' does not satisfy its contract" <<'CPP'
verified unsigned after_return_unreachable_tail(unsigned x)
    expects (x < 8u)
    ensures (result == 9u)
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    return 2u;
    x = 9u;
    return x;
}
CPP

# A label after a `return` that no `goto` names is never reached.
refuse "c++17 c++20" after_return_never_jumped \
    "verified function 'after_return_never_jumped' does not satisfy its contract" <<'CPP'
verified unsigned after_return_never_jumped(unsigned x)
    expects (x < 8u)
    ensures (result == 2u)
{
    return 1u;
dead:
    return 2u;
}
CPP

# Nor is a write under such a label.
refuse "c++17 c++20" after_return_dead_effect \
    "verified function 'after_return_dead_effect' does not satisfy its contract" <<'CPP'
verified unsigned after_return_dead_effect(unsigned x)
    expects (x < 8u)
    ensures (result == 7u)
{
    unsigned y = 1u;
    return y;
dead:
    y = 7u;
    return y;
}
CPP

# A label inside a `case` that a `goto` from another `case` reaches, skipping
# the write before it.
refuse "c++17 c++20" label_in_case \
    "return path 'label_in_case path 1' does not satisfy its contract" \
    "verified function 'label_in_case' does not satisfy its contract" <<'CPP'
verified unsigned label_in_case(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 1u ? 6u : x == 2u ? 6u : 9u))
{
    unsigned y = 0u;
    switch (x) {
    case 1u:
        goto inner;
    case 2u:
        y = 5u;
    inner:
        y++;
        break;
    default:
        y = 9u;
    }
    return y;
}
CPP

# A label after a `case` that returns, reached by a `goto` from an earlier
# `case`.
refuse "c++17 c++20" label_case_forward \
    "return path 'label_case_forward path 1' does not satisfy its contract" \
    "verified function 'label_case_forward' does not satisfy its contract" <<'CPP'
verified unsigned label_case_forward(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 1u ? 3u : x == 2u ? 10u : 9u))
{
    unsigned y = 0u;
    switch (x) {
    case 2u:
        goto after;
    case 1u:
        y = 3u;
        return y;
    after:
        y = y + 7u;
        return y;
    default:
        return 9u;
    }
}
CPP

# An `if` condition variable initialized by `a[i] = i++` from C++17: `i` is
# incremented before the test.
refuse "c++17 c++20" if_index_cxx17 \
    "return path 'if_index_cxx17 path 1' does not satisfy its contract" \
    "return path 'if_index_cxx17 path 2' does not satisfy its contract" <<'CPP'
verified unsigned if_index_cxx17(unsigned x)
    expects (x < 8u)
    ensures (result == (x % 4u == 0u ? 100u : x % 4u + x % 4u))
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (unsigned v = (a[i] = i++)) {
        return v + i;
    }
    return 100u + i;
}
CPP

# `if (unsigned v = x++)`: both arms see the incremented `x`, the `else` arm
# too.
refuse "c++17 c++20" if_else_reads \
    "return path 'if_else_reads path 1' does not satisfy its contract" \
    "return path 'if_else_reads path 2' does not satisfy its contract" \
    "verified function 'if_else_reads' does not satisfy its contract" <<'CPP'
verified unsigned if_else_reads(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 100u : x * 10u + x))
{
    if (unsigned v = x++) {
        return v * 10u + x;
    }
    else {
        return 100u + v + x;
    }
}
CPP

# `if (unsigned v = ++x)`: the variable holds the new value.
refuse "c++17 c++20" if_prefix \
    "return path 'if_prefix path 1' does not satisfy its contract" \
    "verified function 'if_prefix' does not satisfy its contract" <<'CPP'
verified unsigned if_prefix(unsigned x)
    expects (x < 8u)
    ensures (result == x * 10u + x + 1u)
{
    if (unsigned v = ++x) {
        return v * 10u + x;
    }
    return 7u;
}
CPP

# `if (unsigned v = (y = x))`: the assignment to `y` happens whichever arm
# runs.
refuse "c++17 c++20" if_assign \
    "return path 'if_assign path 1' does not satisfy its contract" \
    "return path 'if_assign path 2' does not satisfy its contract" \
    "verified function 'if_assign' does not satisfy its contract" <<'CPP'
verified unsigned if_assign(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 101u : x + 1u))
{
    unsigned y = 1u;
    if (unsigned v = (y = x)) {
        return v + y;
    }
    return 100u + y;
}
CPP

# `if (unsigned v = (y++, x + y))`: the comma's right operand reads the
# incremented `y`.
refuse "c++17 c++20" if_comma \
    "return path 'if_comma path 1' does not satisfy its contract" \
    "verified function 'if_comma' does not satisfy its contract" <<'CPP'
verified unsigned if_comma(unsigned x)
    expects (x < 8u)
    ensures (result == (x + 1u) * 10u + 2u)
{
    unsigned y = 1u;
    if (unsigned v = (y++, x + y)) {
        return v * 10u + y;
    }
    return 7u;
}
CPP

# `if (unsigned v{x++})`: a braced initializer increments too.
refuse "c++17 c++20" if_braced \
    "return path 'if_braced path 1' does not satisfy its contract" \
    "return path 'if_braced path 2' does not satisfy its contract" \
    "verified function 'if_braced' does not satisfy its contract" <<'CPP'
verified unsigned if_braced(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 100u : x * 11u))
{
    if (unsigned v{x++}) {
        return v * 10u + x;
    }
    return 100u + x;
}
CPP

# `if (bool b = x++)`.
refuse "c++17 c++20" if_bool \
    "return path 'if_bool path 1' does not satisfy its contract" \
    "return path 'if_bool path 3' does not satisfy its contract" \
    "verified function 'if_bool' does not satisfy its contract" <<'CPP'
verified unsigned if_bool(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 100u : x))
{
    if (bool b = x++) {
        return b ? x : 99u;
    }
    return 100u + x;
}
CPP

# `switch (unsigned v = x++)` dispatches on the old value and its arms read
# the new `x`.
refuse "c++17 c++20" switch_postfix_dispatch \
    "return path 'switch_postfix_dispatch path 1' does not satisfy its contract" \
    "return path 'switch_postfix_dispatch path 2' does not satisfy its contract" \
    "verified function 'switch_postfix_dispatch' does not satisfy its contract" <<'CPP'
verified unsigned switch_postfix_dispatch(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 3u ? 33u : x))
{
    switch (unsigned v = x++) {
    case 3u:
        return v + x * 10u;
    default:
        return x;
    }
}
CPP

# The same, claimed as if the dispatch read the new value.
refuse "c++17 c++20" switch_postfix_dispatch_2 \
    "return path 'switch_postfix_dispatch path 1' does not satisfy its contract" \
    "return path 'switch_postfix_dispatch path 2' does not satisfy its contract" \
    "verified function 'switch_postfix_dispatch' does not satisfy its contract" <<'CPP'
verified unsigned switch_postfix_dispatch(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 2u ? 32u : x + 1u))
{
    switch (unsigned v = x++) {
    case 3u:
        return v + x * 10u;
    default:
        return x;
    }
}
CPP

# `switch (unsigned v = x--)` with a fallthrough reading the decremented `x`.
refuse "c++17 c++20" switch_fallthrough \
    "return path 'switch_fallthrough path 1' does not satisfy its contract" \
    "return path 'switch_fallthrough path 2' does not satisfy its contract" \
    "verified function 'switch_fallthrough' does not satisfy its contract" <<'CPP'
verified unsigned switch_fallthrough(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 4u ? 8u : x == 5u ? 5u : 99u))
{
    unsigned r = 0u;
    switch (unsigned v = x--) {
    case 4u:
        r = r + v;
        [[fallthrough]];
    case 5u:
        r = r + x;
        break;
    default:
        r = 99u;
    }
    return r;
}
CPP

# A `goto` to a label on an `if` whose condition variable increments `x`.
refuse "c++17 c++20" goto_to_if_variable \
    "return path 'goto_to_if_variable path 1' does not satisfy its contract" \
    "return path 'goto_to_if_variable path 3' does not satisfy its contract" \
    "verified function 'goto_to_if_variable' does not satisfy its contract" <<'CPP'
verified unsigned goto_to_if_variable(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + x : x + x + 20u))
{
    if (x > 3u) {
        goto test;
    }
    x = x + 10u;
test:
    if (unsigned v = x++) {
        return v + x;
    }
    return 0u;
}
CPP

# SPEC: EXPR-020, COVERAGE-040, STMT-002, STMT-003
# The true claims of the same bodies, each proven, each value printed as a
# plain Clang build of the body prints it, and printed again by the erased
# program.
cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

verified unsigned label_index_cxx17(unsigned x)
    expects (x < 8u)
    ensures (result == x % 4u + 1u)
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (x > 3u) {
        goto put;
    }
put:
    a[i] = i++;
    return i;
}

verified unsigned label_self_postfix(unsigned x)
    expects (x < 8u)
    ensures (result == x)
{
    if (x > 3u) {
        goto put;
    }
put:
    x = x++;
    return x;
}

verified unsigned label_comma(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + 1u : x + 6u))
{
    unsigned y = 0u;
    if (x > 3u) {
        goto put;
    }
    y = 5u;
put:
    y = (x++, x + y);
    return y;
}

verified unsigned label_declaration(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + x + 2u : x + x + 22u))
{
    if (x > 3u) {
        goto decl;
    }
    x = x + 10u;
decl:
    unsigned y = x++ + 1u;
    return y + x;
}

verified unsigned after_return_fall(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 5u ? x + 1u : 1u))
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    x++;
    return x;
}

verified unsigned after_return_unreachable_tail(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 5u ? 2u : 1u))
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    return 2u;
    x = 9u;
    return x;
}

verified unsigned after_return_never_jumped(unsigned x)
    expects (x < 8u)
    ensures (result == 1u)
{
    return 1u;
dead:
    return 2u;
}

verified unsigned after_return_dead_effect(unsigned x)
    expects (x < 8u)
    ensures (result == 1u)
{
    unsigned y = 1u;
    return y;
dead:
    y = 7u;
    return y;
}

verified unsigned label_in_case(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 1u ? 1u : x == 2u ? 6u : 9u))
{
    unsigned y = 0u;
    switch (x) {
    case 1u:
        goto inner;
    case 2u:
        y = 5u;
    inner:
        y++;
        break;
    default:
        y = 9u;
    }
    return y;
}

verified unsigned label_case_forward(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 1u ? 3u : x == 2u ? 7u : 9u))
{
    unsigned y = 0u;
    switch (x) {
    case 2u:
        goto after;
    case 1u:
        y = 3u;
        return y;
    after:
        y = y + 7u;
        return y;
    default:
        return 9u;
    }
}

verified unsigned if_index_cxx17(unsigned x)
    expects (x < 8u)
    ensures (result == (x % 4u == 0u ? 101u : x % 4u + x % 4u + 1u))
{
    unsigned a[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x % 4u;
    if (unsigned v = (a[i] = i++)) {
        return v + i;
    }
    return 100u + i;
}

verified unsigned if_else_reads(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 101u : x * 10u + x + 1u))
{
    if (unsigned v = x++) {
        return v * 10u + x;
    }
    else {
        return 100u + v + x;
    }
}

verified unsigned if_prefix(unsigned x)
    expects (x < 8u)
    ensures (result == (x + 1u) * 11u)
{
    if (unsigned v = ++x) {
        return v * 10u + x;
    }
    return 7u;
}

verified unsigned if_assign(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 100u : x + x))
{
    unsigned y = 1u;
    if (unsigned v = (y = x)) {
        return v + y;
    }
    return 100u + y;
}

verified unsigned if_comma(unsigned x)
    expects (x < 8u)
    ensures (result == (x + 2u) * 10u + 2u)
{
    unsigned y = 1u;
    if (unsigned v = (y++, x + y)) {
        return v * 10u + y;
    }
    return 7u;
}

verified unsigned if_braced(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 101u : x * 10u + x + 1u))
{
    if (unsigned v{x++}) {
        return v * 10u + x;
    }
    return 100u + x;
}

verified unsigned if_bool(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 0u ? 101u : x + 1u))
{
    if (bool b = x++) {
        return b ? x : 99u;
    }
    return 100u + x;
}

verified unsigned switch_postfix_dispatch(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 3u ? 43u : x + 1u))
{
    switch (unsigned v = x++) {
    case 3u:
        return v + x * 10u;
    default:
        return x;
    }
}

verified unsigned switch_fallthrough(unsigned x)
    expects (x < 8u)
    ensures (result == (x == 4u ? 7u : x == 5u ? 4u : 99u))
{
    unsigned r = 0u;
    switch (unsigned v = x--) {
    case 4u:
        r = r + v;
        [[fallthrough]];
    case 5u:
        r = r + x;
        break;
    default:
        r = 99u;
    }
    return r;
}

verified unsigned goto_to_if_variable(unsigned x)
    expects (x < 8u)
    ensures (result == (x > 3u ? x + x + 1u : x + x + 21u))
{
    if (x > 3u) {
        goto test;
    }
    x = x + 10u;
test:
    if (unsigned v = x++) {
        return v + x;
    }
    return 0u;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u\n", label_index_cxx17(0u), label_index_cxx17(1u),
                label_index_cxx17(2u), label_index_cxx17(3u), label_index_cxx17(4u), label_index_cxx17(5u),
                label_index_cxx17(6u), label_index_cxx17(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", label_self_postfix(0u), label_self_postfix(1u),
                label_self_postfix(2u), label_self_postfix(3u), label_self_postfix(4u),
                label_self_postfix(5u), label_self_postfix(6u), label_self_postfix(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", label_comma(0u), label_comma(1u), label_comma(2u),
                label_comma(3u), label_comma(4u), label_comma(5u), label_comma(6u), label_comma(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", label_declaration(0u), label_declaration(1u),
                label_declaration(2u), label_declaration(3u), label_declaration(4u), label_declaration(5u),
                label_declaration(6u), label_declaration(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", after_return_fall(0u), after_return_fall(1u),
                after_return_fall(2u), after_return_fall(3u), after_return_fall(4u), after_return_fall(5u),
                after_return_fall(6u), after_return_fall(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", after_return_unreachable_tail(0u),
                after_return_unreachable_tail(1u), after_return_unreachable_tail(2u),
                after_return_unreachable_tail(3u), after_return_unreachable_tail(4u),
                after_return_unreachable_tail(5u), after_return_unreachable_tail(6u),
                after_return_unreachable_tail(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", after_return_never_jumped(0u), after_return_never_jumped(1u),
                after_return_never_jumped(2u), after_return_never_jumped(3u), after_return_never_jumped(4u),
                after_return_never_jumped(5u), after_return_never_jumped(6u), after_return_never_jumped(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", after_return_dead_effect(0u), after_return_dead_effect(1u),
                after_return_dead_effect(2u), after_return_dead_effect(3u), after_return_dead_effect(4u),
                after_return_dead_effect(5u), after_return_dead_effect(6u), after_return_dead_effect(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", label_in_case(0u), label_in_case(1u), label_in_case(2u),
                label_in_case(3u), label_in_case(4u), label_in_case(5u), label_in_case(6u),
                label_in_case(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", label_case_forward(0u), label_case_forward(1u),
                label_case_forward(2u), label_case_forward(3u), label_case_forward(4u),
                label_case_forward(5u), label_case_forward(6u), label_case_forward(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_index_cxx17(0u), if_index_cxx17(1u), if_index_cxx17(2u),
                if_index_cxx17(3u), if_index_cxx17(4u), if_index_cxx17(5u), if_index_cxx17(6u),
                if_index_cxx17(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_else_reads(0u), if_else_reads(1u), if_else_reads(2u),
                if_else_reads(3u), if_else_reads(4u), if_else_reads(5u), if_else_reads(6u),
                if_else_reads(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_prefix(0u), if_prefix(1u), if_prefix(2u), if_prefix(3u),
                if_prefix(4u), if_prefix(5u), if_prefix(6u), if_prefix(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_assign(0u), if_assign(1u), if_assign(2u), if_assign(3u),
                if_assign(4u), if_assign(5u), if_assign(6u), if_assign(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_comma(0u), if_comma(1u), if_comma(2u), if_comma(3u),
                if_comma(4u), if_comma(5u), if_comma(6u), if_comma(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_braced(0u), if_braced(1u), if_braced(2u), if_braced(3u),
                if_braced(4u), if_braced(5u), if_braced(6u), if_braced(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", if_bool(0u), if_bool(1u), if_bool(2u), if_bool(3u), if_bool(4u),
                if_bool(5u), if_bool(6u), if_bool(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", switch_postfix_dispatch(0u), switch_postfix_dispatch(1u),
                switch_postfix_dispatch(2u), switch_postfix_dispatch(3u), switch_postfix_dispatch(4u),
                switch_postfix_dispatch(5u), switch_postfix_dispatch(6u), switch_postfix_dispatch(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", switch_fallthrough(0u), switch_fallthrough(1u),
                switch_fallthrough(2u), switch_fallthrough(3u), switch_fallthrough(4u),
                switch_fallthrough(5u), switch_fallthrough(6u), switch_fallthrough(7u));
    std::printf("%u %u %u %u %u %u %u %u\n", goto_to_if_variable(0u), goto_to_if_variable(1u),
                goto_to_if_variable(2u), goto_to_if_variable(3u), goto_to_if_variable(4u),
                goto_to_if_variable(5u), goto_to_if_variable(6u), goto_to_if_variable(7u));
    return 0;
}
CPP
expected=$(printf '%s\n' \
    '1 2 3 4 1 2 3 4' \
    '0 1 2 3 4 5 6 7' \
    '6 7 8 9 5 6 7 8' \
    '22 24 26 28 10 12 14 16' \
    '1 1 1 1 1 1 7 8' \
    '1 1 1 1 1 1 2 2' \
    '1 1 1 1 1 1 1 1' \
    '1 1 1 1 1 1 1 1' \
    '9 1 6 9 9 9 9 9' \
    '9 3 7 9 9 9 9 9' \
    '101 3 5 7 101 3 5 7' \
    '101 12 23 34 45 56 67 78' \
    '11 22 33 44 55 66 77 88' \
    '100 2 4 6 8 10 12 14' \
    '22 32 42 52 62 72 82 92' \
    '101 12 23 34 45 56 67 78' \
    '101 2 3 4 5 6 7 8' \
    '1 2 3 43 5 6 7 8' \
    '99 99 99 99 7 4 99 99' \
    '21 23 25 27 9 11 13 15')
for standard in c++17 c++20; do
    log="$run/accepted.$standard.log"
    "$CPPL" "-std=$standard" --cppl-trust-report "--cppl-emit-projection=$run/accepted.$standard.runtime.cpp" \
        "$run/accepted.cpp" -o "$run/accepted.$standard" > "$log" 2>&1 ||
        fail "the true claims were refused in $standard" "$log"
    grep -Eq '^Function contracts proven: +20$' "$log" ||
        fail "the true claims were not all proven in $standard" "$log"
    grep -Eq '^Unresolved obligations: +0$' "$log" ||
        fail "the true claims left obligations unresolved in $standard" "$log"
    grep -Eq '^Contracts holding vacuously: 0$' "$log" || fail "a true claim held vacuously in $standard" "$log"
    [ "$("$run/accepted.$standard")" = "$expected" ] ||
        fail "the true claims did not print what they claim in $standard"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror=unsequenced \
        "$run/accepted.$standard.runtime.cpp" -o "$run/accepted.$standard.erased" \
        > "$run/accepted.$standard.erased.log" 2>&1 ||
        fail "the erased program did not build in $standard" "$run/accepted.$standard.erased.log"
    [ "$("$run/accepted.$standard.erased")" = "$expected" ] ||
        fail "the erased program printed otherwise in $standard"
done

echo 'labels and condition variables claimed past their effects or paths are refused; true claims hold'
