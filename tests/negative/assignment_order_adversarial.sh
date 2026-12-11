#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-020, VERIFIED-039
#
# An assignment's right operand sequenced before its left from C++17 (C++17
# [expr.ass]), attacked. Each program claims of an assignment what holds only
# if its two operands named distinct storage, or only if the left operand's
# effect came first: `a = b++` and `a += b++` through two references that may
# be one object, `to.n = from.n++` and `n = from.n++` through an object and
# `this`, `a[i++] = j` where `j` may be `i`, and the value of `a[i++] = ++i`,
# `a[i++] = (i = 3u)` and `a[i++] = (i++, i)` taken as what the left operand's
# effect left behind. Each is refused with its exact diagnostic in C++17 and
# C++20, writes no program and is never described as proven; before C++17,
# where the operands are unsequenced, each is refused as unordered. The true
# claims of the same statements are proven and hold when the program runs,
# references aliased included. Every refused claim is false for some call C++
# allows. The accepted counterparts are `fixtures/nested_effects.cpp`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/assignment-order-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# write <name> <main>: the program on standard input, with <main> as the body
# of its `main`.
write() {
    {
        cat
        printf '\nint main() {\n%s\n}\n' "$2"
    } > "$run/$1.cpp"
}

# refuse_in <standards> <name> <diagnostic>...: the program written as <name>,
# refused in each standard with every diagnostic.
refuse_in() {
    local standards="$1" name="$2"
    shift 2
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

# accept <name> <proven> <output>: the program written as <name>, its <proven>
# contracts proven in C++17 and C++20, and printing <output> when it runs.
accept() {
    local name="$1" proven="$2" output="$3" standard log
    for standard in c++17 c++20; do
        log="$run/$name.$standard.log"
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            fail "$name was refused in $standard" "$log"
        grep -Eq "^Function contracts proven: +$proven\$" "$log" ||
            fail "$name did not prove $proven contracts in $standard" "$log"
        grep -Eq '^Unresolved obligations: +0$' "$log" || fail "$name left obligations unresolved in $standard" "$log"
        [ "$("$run/$name.$standard")" = "$output" ] || fail "$name did not print $output in $standard"
    done
}

path() {
    echo "return path '$1 path $2' does not satisfy its contract"
}

UNORDERED="does not establish that C++ orders"

# SPEC: VERIFIED-039, EXPR-020
# Each claims what holds only when the two references are distinct: with
# `step(v, v)`, `a = b++` assigns the value `b` held first after the increment,
# so `b` is unchanged; with `add(v, v)`, `a += b++` adds to the incremented
# value; with `put(v, v)`, `a[i++] = j` increments `j` too; with `take(s, s)`
# and `s.take(s)`, the member assigned is the member incremented.
write aliases 'return 0;' <<'CPP'
verified void step(unsigned& a, unsigned& b)
    expects (b < 100u)
    ensures (b == old(b) + 1u)
{
    a = b++;
}

verified void add(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (a == old(a) + old(b))
{
    a += b++;
}

verified void put(unsigned& i, unsigned& j)
    expects (i < 3u && j < 3u)
    ensures (j == old(j))
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    a[i++] = j;
}

struct S {
    unsigned n;

    verified void take(S& from)
        expects (from.n < 100u)
        ensures (from.n == old(from.n) + 1u)
    {
        n = from.n++;
    }
};

verified void take(S& to, S& from)
    expects (from.n < 100u)
    ensures (from.n == old(from.n) + 1u)
{
    to.n = from.n++;
}
CPP
refuse_in "c++17 c++20" aliases "$(path step 1)" "$(path add 1)" "$(path put 1)" "$(path S::take 1)" "$(path take 1)"
refuse_in c++14 aliases "verified function 'step' has a body this implementation cannot state as a value" "$UNORDERED"

# SPEC: EXPR-020
# The value of each assignment is the value its right operand yielded before
# the left operand's increment, not what the increment left behind.
write values 'return 0;' <<'CPP'
verified unsigned prefixed(unsigned x)
    expects (x < 3u)
    ensures (result == x + 2u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = ++i;
}

verified unsigned assigned(unsigned x)
    expects (x < 3u)
    ensures (result == 4u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = (i = 3u);
}

verified unsigned comma(unsigned x)
    expects (x < 3u)
    ensures (result == x + 2u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = (i++, i);
}
CPP
refuse_in "c++17 c++20" values "$(path prefixed 1)" "$(path assigned 1)" "$(path comma 1)"
refuse_in c++14 values "verified function 'prefixed' has a body this implementation cannot state as a value" "$UNORDERED"

# SPEC: EXPR-020, VERIFIED-039
# The true claims of the same statements, called with the references aliased.
write held '
    unsigned v = 3u;
    step(v, v);
    S s{5u};
    s.take(s);
    std::printf("%u %u %u %u %u %u\n", v, s.n, prefixed(1u), assigned(1u), comma(1u), held_index(1u));
    return 0;' <<'CPP'
#include <cstdio>

verified void step(unsigned& a, unsigned& b)
    expects (b < 100u)
    ensures (a == old(b))
{
    a = b++;
}

struct S {
    unsigned n;

    verified void take(S& from)
        expects (from.n < 100u)
        ensures (n == old(from.n))
    {
        n = from.n++;
    }
};

verified unsigned prefixed(unsigned x)
    expects (x < 3u)
    ensures (result == x + 1u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = ++i;
}

verified unsigned assigned(unsigned x)
    expects (x < 3u)
    ensures (result == 3u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = (i = 3u);
}

verified unsigned comma(unsigned x)
    expects (x < 3u)
    ensures (result == x + 1u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    return a[i++] = (i++, i);
}

verified unsigned held_index(unsigned x)
    expects (x < 3u)
    ensures (result == x + 2u)
{
    unsigned a[6] = {0u, 0u, 0u, 0u, 0u, 0u};
    unsigned i = x;
    a[i++] = ++i;
    return i;
}
CPP
accept held 6 "3 5 2 3 2 3"

echo 'assignments claimed past an alias or past their left operand effect are refused, and their true claims hold'
