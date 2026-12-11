#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-020, COVERAGE-040
#
# Braced lists, `do` and `switch` conditions and forward `goto`, attacked
# (SPEC.md EXPR-002, EXPR-020, C.11, COVERAGE-040, EDGECASE-089). Each program
# here claims a value its runtime does not compute, or uses a form whose order
# or reach this implementation does not establish; each is refused with its
# exact diagnostic, writes no program and is never described as proven:
#
#   - a list whose element is read before a later element's effect, claimed as
#     if read after it: through a call, a reference, an alias of an element, a
#     selection, a nested list, a `bool` or an enumeration;
#   - lists whose order is not their written order (designators out of
#     declaration order, a parenthesized constructor call), whose builder never
#     reads the recorded element, or whose members bind a reference;
#   - `switch` and `do` conditions with effects, claimed as if each case or
#     test read the value before the effect, or as if fall-through stopped;
#   - a `goto` whose join is claimed from one path, a label read on a path that
#     skipped its local's declaration, a jump out of an unsafe block, a label
#     after a return, and a jump that skips a loop's step.
#
# The accepted counterparts, run and compared with the erased program, are
# `e2e/control_effects_adversarial.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/control-effects-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <standards> <diagnostic>...: the program on standard input,
# after the shared types, refused in each standard with every diagnostic.
refuse() {
    local name="$1" standards="$2"
    shift 2
    {
        printf '%s\n\n' "$types"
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

body() {
    echo "verified function '$1' has a body this implementation cannot state as a value: $2"
}
contract() {
    echo "verified function '$1' does not satisfy its contract"
}
path() {
    echo "return path '$1 path $2' does not satisfy its contract"
}
unsequenced="a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)"
unread="an element of a braced list read before a later element's side effect is not read where the list is built, which is not modeled; write the effect as a statement of its own"

types='struct P {
    unsigned a;
    unsigned b;
};

struct T3 {
    unsigned a;
    unsigned b;
    unsigned c;
};

struct H {
    P p;
    unsigned c;
};

enum class E : unsigned { zero, one };

struct EP {
    E e;
    unsigned v;
};

struct Q {
    bool f;
    unsigned v;
};

verified unsigned id(unsigned v)
    ensures (result == v)
{
    return v;
}'

# --- Braced lists ----------------------------------------------------------------

# SPEC: EXPR-002, EXPR-020
# An element before a later element's effect is the value it held there; each
# claim below is the value after the effect.
refuse list_values "c++14 c++17 c++20" \
    "$(contract inner_effect)" "$(contract call_element)" "$(contract reference_element)" \
    "$(contract reference_increment)" "$(contract element_alias)" "$(path conditional_element 1)" \
    "$(path conditional_element_after 1)" "$(contract three_elements)" "$(contract bool_element)" \
    "$(path enum_element 2)" "$(contract unevaluated_list)" "$(contract two_lists)" "$(contract copied_list)" <<'CPP'
verified unsigned inner_effect(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10101u)
{
    H h{{x, x++}, x};
    return h.p.a * 10000u + h.p.b * 100u + h.c;
}

verified unsigned call_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x)
{
    P p{id(x), x++};
    return p.a * 100u + p.b;
}

verified unsigned reference_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x)
{
    unsigned& r = x;
    P p{r, x++};
    return p.a * 100u + p.b;
}

verified unsigned reference_increment(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x + x + 1u)
{
    unsigned& r = x;
    P p{x, r++};
    return p.a * 100u + p.b + x;
}

verified unsigned element_alias(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x)
{
    unsigned arr[2] = {x, 0u};
    unsigned& r = arr[0];
    P p{r, arr[0]++};
    return p.a * 100u + p.b;
}

verified unsigned conditional_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 5u ? x + 1u : 0u) * 100u + x)
{
    P p{x > 5u ? x : 0u, x++};
    return p.a * 100u + p.b;
}

verified unsigned conditional_element_after(unsigned x)
    expects (x < 10u)
    ensures (result == x * 100u + (x > 5u ? x : 0u))
{
    P p{x++, x > 5u ? x : 0u};
    return p.a * 100u + p.b;
}

verified unsigned three_elements(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10101u)
{
    T3 t{x, x++, x};
    return t.a * 10000u + t.b * 100u + t.c;
}

verified unsigned bool_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u > 3u ? 100u : 0u) + x)
{
    Q q{x > 3u, x++};
    return (q.f ? 100u : 0u) + q.v;
}

verified unsigned enum_element(unsigned x)
    expects (x < 10u)
    ensures (result == 100u + x)
{
    E e = x > 3u ? E::one : E::zero;
    EP q{e, x++};
    return (q.e == E::one ? 100u : 0u) + q.v;
}

// `sizeof` evaluates nothing: the increment never happens.
verified unsigned unevaluated_list(unsigned x)
    expects (x < 10u)
    ensures (result == x + 1u)
{
    unsigned s = sizeof(P{x, x++});
    return x + 0u * s;
}

verified unsigned two_lists(unsigned x)
    expects (x < 10u)
    ensures (result == x * 1111u)
{
    P p{x, x++};
    P q{x, x++};
    return p.a * 1000u + p.b * 100u + q.a * 10u + q.b;
}

verified unsigned copied_list(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x + 2u)
{
    P p{x, x++};
    P q = p;
    q.a = q.a + 1u;
    return p.a * 100u + q.a;
}
CPP

# SPEC: EXPR-002, EDGECASE-039
# Designators out of declaration order initialize, and evaluate, in
# declaration order, not as written, and a list mixing named and positional
# elements is not C++: each is refused by name.
refuse designators c++20 \
    "$(body reordered "local 's' of type 'P' is initialized by a list naming its members out of their declaration order, or one twice, which C++ does not have")" \
    "$(body array_reordered "a side effect inside an operand whose evaluation this implementation does not model is not modeled; write it as a statement of its own")" \
    "$(body mixed "local 't' of type 'T3' is initialized by a list mixing named and positional elements, which C++ does not have")" <<'CPP'
verified unsigned reordered(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x)
{
    P s{.b = x++, .a = x};
    return s.a * 100u + s.b;
}

verified unsigned array_reordered(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x)
{
    unsigned a[2] = {[1] = x++, [0] = x};
    return a[0] * 100u + a[1];
}

verified unsigned mixed(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10101u)
{
    T3 t{.a = x, x++, x};
    return t.a * 10000u + t.b * 100u + t.c;
}
CPP

# SPEC: EXPR-002
# A returned list read as if built after its later element's effect, a list
# handed to a call claimed to hold its element read after the later effect, a
# list whose recorded element no builder reads, a reference member bound
# before a later effect, braces left out of a nested member read as if an
# element's effect came first, a constructor's
# parenthesized arguments, and a list beside a read outside it.
refuse list_forms "c++17 c++20" \
    "$(path returned 1)" "$(path passed 1)" "$(path passed_braces 1)" \
    "$(body discarded_comma "$unread")" \
    "$(body bound "local 'q' has type 'R', which is not modeled: component 'r' has an unmodeled type 'unsigned int &'")" \
    "$(body bound_const "local 'q' has type 'CR', which is not modeled: component 'r' has an unmodeled type 'const unsigned int &'")" \
    "$(contract elided)" "$(contract elided_array)" \
    "$(body constructed "$unsequenced")" "$(body beside "$unsequenced")" "$(body tested "$unsequenced")" <<'CPP'
struct R {
    unsigned& r;
    unsigned v;
};

struct CR {
    const unsigned& r;
    unsigned v;
};

struct C {
    unsigned a;
    unsigned b;

    C(unsigned p, unsigned q) : a(p), b(q) {}
};

verified unsigned take(P p)
    expects (p.a < 1000u && p.b < 1000u)
    ensures (result == p.a * 100u + p.b)
{
    return p.a * 100u + p.b;
}

verified P returned(unsigned x)
    expects (x < 10u)
    ensures (result.a == x + 1u && result.b == x)
{
    return {x, x++};
}

verified unsigned passed(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u + 1u)
{
    return take(P{x, x++});
}

verified unsigned passed_braces(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u + 1u)
{
    return take({x, x++});
}

verified unsigned discarded_comma(unsigned x)
    expects (x < 10u)
    ensures (result == x + 1u)
{
    unsigned y = (P{x, x++}, x);
    return y;
}

// A reference member designates x, which the later element increments.
verified unsigned bound(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    R q{x, x++};
    return q.r * 100u + q.v;
}

verified unsigned bound_const(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    CR q{x, x++};
    return q.r * 100u + q.v;
}

// Braces left out of `h.p` (C++ [dcl.init.aggr]): each element is read before
// the next is evaluated, so the increment reaches no member. The true claim
// is proven in `fixtures/brace_elision.cpp` (`ordered`); this one is what reading
// the increment first would give.
verified unsigned elided(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10101u + 10100u)
{
    H h{x, x, x++};
    return h.p.a * 10000u + h.p.b * 100u + h.c;
}

verified unsigned elided_array(unsigned x)
    expects (x < 10u)
    ensures (result == x * 1111u)
{
    unsigned m[2][2] = {x, x++, x, x++};
    return m[0][0] * 1000u + m[0][1] * 100u + m[1][0] * 10u + m[1][1] + 0u * x;
}

// A constructor's parenthesized arguments are indeterminately sequenced.
verified unsigned constructed(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    C c(x, x++);
    return c.a * 100u + c.b;
}

verified unsigned beside(unsigned x)
    expects (x < 10u)
    ensures (result == x + x + 1u)
{
    unsigned y = P{x, x++}.a + x;
    return y;
}

verified unsigned tested(unsigned x)
    expects (x < 10u)
    ensures (result == 0u)
{
    if (P{x, x++}.a < x) {
        return 1u;
    }
    return 0u;
}
CPP

# --- switch and do conditions ------------------------------------------------------

# SPEC: EXPR-020
# A switch compares the value its condition yields, once, after its effects;
# a do-while runs its condition's effects at every test, the last included.
refuse conditions "c++17 c++20" \
    "$(path fell_through 2)" "$(path nested_switch 1)" "$(path compound_condition 1)" "$(path comma_condition 1)" \
    "$(path switched_goto 1)" "$(path broken_do 2)" "$(path comma_test 1)" <<'CPP'
// Case 1 falls through into case 2: 112, not 12.
verified unsigned fell_through(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 1u : x == 1u ? 12u : x == 2u ? 100u : (x + 1u) * 1000u))
{
    unsigned r = 0u;
    switch (x++) {
        case 0u:
            r = x;
            break;
        case 1u:
            r = x + 10u;
            [[fallthrough]];
        case 2u:
            r = r + 100u;
            break;
        default:
            r = x * 1000u;
            break;
    }
    return r;
}

// The inner switch increments again: 3, not 2.
verified unsigned nested_switch(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 1u ? 2u : x + 1u))
{
    unsigned r = 0u;
    switch (x++) {
        case 1u:
            switch (x++) {
                case 2u:
                    r = x;
                    break;
                default:
                    r = 50u;
                    break;
            }
            break;
        default:
            r = x;
            break;
    }
    return r;
}

verified unsigned compound_condition(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 4u ? 60u : x + 2u))
{
    unsigned y = x;
    switch (y += 2u) {
        case 4u:
            return y * 10u;
        default:
            return y;
    }
}

verified unsigned comma_condition(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 1u ? 102u : x + 1u))
{
    unsigned y = 0u;
    switch ((y = x + 1u, y * 2u)) {
        case 2u:
            return y + 100u;
        default:
            return y;
    }
}

verified unsigned switched_goto(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 0u : 50u))
{
    switch (x++) {
        case 0u:
            goto out;
        default:
            break;
    }
    x = 50u;
out:
    return x;
}

// `break` leaves before the test: i stops at 3.
verified unsigned broken_do(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 3u ? x + 1u : 4u))
{
    unsigned i = 0u;
    do
        invariant (i <= 3u && i <= x + 1u)
        decreases (4u - i)
    {
        if (i == 3u) {
            break;
        }
    } while (i++ < x);
    return i;
}

// The last test's decrement leaves k wrapped past zero.
verified unsigned comma_test(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u)
{
    unsigned k = x;
    unsigned n = 0u;
    do
        invariant (k <= x && n + k == x)
        decreases (k)
    {
    } while ((n++, k--) > 0u);
    return n * 100u + k;
}
CPP

# SPEC: EXPR-002, EXPR-020
# A switch condition variable's initializer writes x before either arm reads
# it, so a contract stated as if the increment were dropped fails on both
# arms; a switch with an init-statement is not lowered.
refuse condition_forms "c++17 c++20" "$(path declared 1)" "$(path declared 2)" \
    "$(body initialized "a 'switch' statement with an init-statement is not modeled")" <<'CPP'
verified unsigned declared(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 0u : x * 101u + 1000u))
{
    switch (unsigned v = x++) {
        case 0u:
            return v * 100u + x;
        default:
            return v * 100u + x + 1000u;
    }
}

verified unsigned initialized(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    switch (unsigned v = x++; v % 3u) {
        case 0u:
            return v;
        default:
            return v;
    }
}
CPP

# --- Forward goto ----------------------------------------------------------------

# SPEC: EDGECASE-089, VERIFIED-022
# What holds after a label is what holds on each path into it: a claim from
# one path, a value read where a path skipped its declaration, a shadowing
# local read on the path that skipped it, and a jump that skips a loop's step.
refuse joins "c++17 c++20" "$(path joined_low 3)" "$(path joined_mid 2)" \
    "$(body skipped "local 'z' is read where it holds no modeled value, such as in its own initializer")" \
    "$(body shadowed "local 'z' is read where it holds no modeled value, such as in its own initializer")" \
    "loop measure 'stalled loop at line" "measure' is not shown to decrease on every iteration" <<'CPP'
verified unsigned joined_low(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 3u ? 11u : 20u))
{
    unsigned r = 0u;
    if (x < 3u) {
        r = 1u;
        goto join;
    }
    if (x < 6u) {
        r = 2u;
        goto join;
    }
    r = 3u;
join:
    return r * 10u + (x < 3u ? 1u : 0u);
}

verified unsigned joined_mid(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 6u ? 11u : 30u))
{
    unsigned r = 0u;
    if (x < 3u) {
        r = 1u;
        goto join;
    }
    if (x < 6u) {
        r = 2u;
        goto join;
    }
    r = 3u;
join:
    return r * 10u + (x < 3u ? 1u : 0u);
}

verified unsigned skipped(unsigned x)
    expects (x < 10u)
    ensures (result == x + 4u)
{
    unsigned r = x;
    if (x > 5u) {
        goto skip;
    }
wrap:
    unsigned z;
    z = 4u;
skip:
    return r + z;
}

verified unsigned shadowed(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 5u ? 1u : 4u))
{
    unsigned z = 1u;
    {
        if (x > 5u) {
            goto skip;
        }
    wrap:
        unsigned z;
        z = 4u;
    skip:
        return z + 0u * x;
    }
}

// At 3 the jump skips the step: the loop never ends.
verified unsigned stalled(unsigned x)
    expects (x < 10u)
    ensures (result == 10u)
{
    unsigned i = 0u;
    while (i < 10u)
        invariant (i <= 10u)
        decreases (10u - i)
    {
        if (i == 3u) {
            goto next;
        }
        ++i;
    next:;
    }
    return i + 0u * x;
}
CPP

# SPEC: COVERAGE-040, UNSAFE-005
# A jump out of an unsafe block leaves from the block's end state, and the path
# it takes must meet the contract: here it skips the assignment the claim rests
# on. A label only a jump reaches after a return is lowered too, and its path
# must meet the contract.
refuse jumps "c++17 c++20" \
    "$(path escaped 1)" \
    "$(path after_return 1)" <<'CPP'
verified unsigned escaped(unsigned x)
    expects (x < 10u)
    ensures (result == 99u)
{
    unsigned r = x;
    unsafe {
        goto done;
    }
    r = 99u;
done:
    return r;
}

verified unsigned after_return(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    if (x < 5u) {
        goto small;
    }
    return x;
small:
    return x + 100u;
}
CPP

echo 'braced lists, switch and do conditions and forward jumps that claim another value, or whose order or reach is not established, are refused'
