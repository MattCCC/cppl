#!/usr/bin/env bash
# SPEC: CONTRACT-009, VERIFIED-039
#
# `old(e)`, attacked (SPEC.md CONTRACT-009, VERIFIED-031, VERIFIED-039). An
# entry value is `e` read as the call found it; each program here claims of
# one what holds only if two references, a reference and a member, `this` and
# another object, a `const` reference and a writable one, or an object and its
# member were distinct storage; or instantiates a callee's entry values at the
# wrong state; or confuses the binders of nested quantifiers with the entry
# state. Each is refused with its exact diagnostic, writes no program and is
# never described as proven. Every claim is false for some call C++ allows.
# The accepted counterparts are `e2e/control_effects_adversarial.sh` and
# `e2e/entry_values.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/entry-values-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <diagnostic>...: the program on standard input, refused in
# C++17 and C++20 with every diagnostic.
refuse() {
    local name="$1"
    shift
    {
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in c++17 c++20; do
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

path() {
    echo "return path '$1 path $2' does not satisfy its contract"
}

# SPEC: VERIFIED-039, CONTRACT-009
# Each claims an object unchanged that a call may reach through another name:
# `bump_first(v, v)`, `a.add_from(a.n)`, `a.transfer(a)`, `touch(v, v)`,
# `bump_array(arr, arr)`, `bump_member(p, p.first)` and `b.move(v, v)`.
refuse aliases "$(path bump_first 1)" "$(path Acc::add_from 1)" "$(path Acc::transfer 1)" "$(path touch 1)" \
    "$(path bump_array 1)" "$(path bump_member 1)" "$(path Mover::move 1)" \
    "call-site precondition for 'drain -> drain' is not proven" <<'CPP'
verified void bump_first(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (a == old(a) + 1u && b == old(b))
{
    a = a + 1u;
}

struct Acc {
    unsigned n;

    verified void add_from(unsigned& r)
        expects (n < 100u && r < 100u)
        ensures (n == old(n) + 1u && r == old(r))
    {
        n = n + 1u;
    }

    verified void transfer(Acc& other)
        expects (n > 0u && n < 100u && other.n < 100u)
        ensures (n == old(n) - 1u && other.n == old(other.n) + 1u)
    {
        n = n - 1u;
        other.n = other.n + 1u;
    }
};

// A `const` reference promises nothing of what another name writes.
verified void touch(const unsigned& c, unsigned& m)
    expects (c < 100u && m < 100u)
    ensures (c == old(c) && m == old(m) + 1u)
{
    m = m + 1u;
}

verified void bump_array(unsigned (&a)[2], unsigned (&b)[2])
    expects (a[0] < 100u && b[0] < 100u)
    ensures (a[0] == old(a[0]) + 1u && b[0] == old(b[0]))
{
    a[0] = a[0] + 1u;
}

struct Pair {
    unsigned first;
    unsigned second;
};

verified void bump_member(Pair& p, unsigned& r)
    expects (p.first < 100u && r < 100u)
    ensures (p.first == old(p.first) + 1u && r == old(r))
{
    p.first = p.first + 1u;
}

struct Mover {
    virtual ~Mover() = default;

    verified virtual void move(unsigned& from, unsigned& to) const
        expects (from > 0u && from < 100u && to < 100u)
        ensures (from == old(from) - 1u && to == old(to) + 1u)
    {
        from = from - 1u;
        to = to + 1u;
    }
};

// The recursive call's second argument is the first's storage too.
verified void drain(unsigned& x, unsigned& y)
    expects (x < 50u && y < 50u)
    ensures (x == 0u && y == old(y))
    decreases (x)
{
    if (x > 0u) {
        x = x - 1u;
        drain(x, y);
    }
}
CPP

# SPEC: CONTRACT-009, VERIFIED-031
# A caller instantiates a callee's entry values at the state before each call:
# two calls, or a call in a loop, step twice and three times, not once. An
# entry value of a pure call is the call in the entry state.
refuse instances "$(path two_steps 1)" "$(path steps 1)" "$(path grow 1)" "$(path take 1)" <<'CPP'
pure unsigned twice(unsigned v) {
    return v + v;
}

verified void step(unsigned& x)
    expects (x < 1000u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

verified unsigned two_steps(unsigned start)
    expects (start < 100u)
    ensures (result == start + 1u)
{
    unsigned v = start;
    step(v);
    step(v);
    return v;
}

verified unsigned steps(unsigned start)
    expects (start < 100u)
    ensures (result == start + 1u)
{
    unsigned v = start;
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u && v <= start + i && v >= start)
        decreases (3u - i)
    {
        step(v);
        i = i + 1u;
    }
    return v;
}

verified void grow(unsigned& r)
    expects (r < 100u)
    ensures (r == old(twice(r)) + 1u)
{
    r = twice(r) + 2u;
}

// The result is the entry value; the parameter is left at zero.
verified unsigned take(unsigned& r)
    expects (r < 100u)
    ensures (result == old(r) && r == 0u && forall (unsigned k) { k == result -> k == r })
{
    unsigned v = r;
    r = 0u;
    return v;
}
CPP

# SPEC: CONTRACT-009, FORALL-001
# Nested binders beside an entry value and a result: each claim swaps a
# binder, reads the final value for the entry value, or reads another
# parameter's entry value.
refuse binders "$(path nested 1)" "$(path swapped 1)" "$(path existential 1)" "$(path other_entry 1)" \
    "$(path three_binders 1)" "$(path result_final 1)" "$(path result_existential 1)" \
    "$(path result_nested 1)" <<'CPP'
verified void nested(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { i == a && j == old(a) -> i == j } })
{
    a = a + 1u;
}

verified void swapped(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { j == a && i == old(a) -> i == j + 1u } })
{
    a = a + 1u;
}

verified void existential(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (exists (unsigned k) { k == a && a == k + 1u })
{
    a = a + 1u;
}

verified void other_entry(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (exists (unsigned k) { k == old(b) && a == k + 1u })
{
    a = a + 1u;
}

verified void three_binders(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { forall (unsigned k) { i == a && j == old(a) && k == b -> i == k + j } } })
{
    a = a + 1u;
}

verified unsigned result_final(unsigned& a)
    expects (a < 100u)
    ensures (forall (unsigned k) { k == result -> k == a + 10u })
{
    unsigned v = a;
    a = a + 1u;
    return v + 10u;
}

verified unsigned result_existential(unsigned& a)
    expects (a < 100u)
    ensures (exists (unsigned k) { k == old(a) && result == k })
{
    unsigned v = a;
    a = a + 1u;
    return v + 10u;
}

verified unsigned result_nested(unsigned& a)
    expects (a < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { i == result && j == a -> i == j + 10u } })
{
    unsigned v = a;
    a = a + 1u;
    return v + 10u;
}
CPP

# SPEC: CONTRACT-009
# An entry value of an element at an index the body moves, and an entry value
# of a quantified proposition, are not stated.
refuse moved_index \
    "verified function 'shift' cannot be stated to the formal core: 'bounded(old(i) < 4)" \
    "is not a specification expression, so the entry values of the postcondition it stands in cannot be stated" <<'CPP'
verified void shift(unsigned (&a)[4], unsigned& i)
    expects (i < 3u && a[i] < 100u)
    ensures (a[old(i)] == old(a[i]) + 1u && i == old(i) + 1u)
{
    a[i] = a[i] + 1u;
    i = i + 1u;
}
CPP

refuse quantified_entry "nested or malformed formal syntax is not supported in this proposition" <<'CPP'
verified void equal_at_entry(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (old(forall (unsigned k) { k == a -> k == b }))
{
    a = a + 1u;
}
CPP

echo 'entry values claimed past an alias, at the wrong call state or across swapped binders are refused'
