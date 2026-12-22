#!/usr/bin/env bash
# SPEC: EXISTS-001, EXISTS-003
#
# Existentials that must not verify: one with no witness, one whose witness
# would have to escape the scope that opens it, evidence for another
# existential, an existential owed at a call where no witness is in scope, and
# malformed ones. Each is refused with an error, writes no program, and is never
# described as proven: failing to find a witness proves nothing.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/existential-negative.XXXXXX")

# reject <name> <diagnostic>: the program on standard input, refused with the
# diagnostic.
reject() {
    local name="$1" diagnostic="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "an existential that does not hold was accepted: $name" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a refused existential wrote a program: $name" >&2
        exit 1
    fi
    if grep -q 'PROVEN' "$run/$name.log"; then
        echo "a refused existential was described as proven: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -Eq "$diagnostic" "$run/$name.log"; then
        echo "$name was not refused with: $diagnostic" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# No value is one more than itself: no witness exists, so none is found, and
# the obligation stays open rather than being decided either way.
reject no_witness 'law .wrong. is not proven' <<'CPP'
law wrong(unsigned x) proves (exists (unsigned y) { Eq<unsigned>(y + 1u, y) });
CPP
grep -q 'status UNRESOLVED' "$run/no_witness.log"

# SPEC: DEP-007, EXISTS-003, EXISTS-004, ARITH-007, ARITH-008.
reject later_binder 'law .capture. is not proven' <<'CPP'
law capture(unsigned n)
    proves (exists (unsigned x) { forall (unsigned n) { x + 37u == n } });
CPP
reject empty_bound 'law .outside. is not proven' <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
law outside(unsigned n)
    proves (exists (Below<n> x) { forall (unsigned j) { x + 1u == n && j <= j } });
CPP
reject wrong_sign 'law .wrong_sign. is not proven' <<'CPP'
law wrong_sign() proves (exists (@Z z) { z / 11 == -17 && z % 11 == 4 });
CPP
reject truncated 'law .truncated. is not proven' <<'CPP'
law truncated() proves (exists (unsigned char x) { static_cast<unsigned>(x) + 52u == 308u });
CPP

# True, since the Gray code `y ^ (y >> 1)` is a bijection, but its witness is no
# literal or term in scope: the search does not find it, and not finding it
# proves nothing either way.
reject unprovable 'law .hidden. is not proven' <<'CPP'
law hidden(unsigned x) proves (exists (unsigned y) { Eq<unsigned>(y ^ (y >> 1u), x) });
CPP
grep -q 'status UNRESOLVED' "$run/unprovable.log"

# The premise has a witness, three, but nothing ties it to `x`: concluding
# something of `x` would need the witness to leave the scope that opens it.
reject escaping_witness 'law .escape. is not proven' <<'CPP'
law escape(unsigned x) proves ((exists (unsigned y) { Eq<unsigned>(y, 3u) }) ==> Eq<unsigned>(x, 3u));
CPP

# Evidence for one existential is not evidence for another.
reject other_existential "'h' does not prove what proof 'mismatch' claims" <<'CPP'
proof mismatch(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) ==> exists (unsigned y) { Eq<unsigned>(x, y + 2u) })
{
    assume h : exists (unsigned y) { Eq<unsigned>(x, y + 1u) };
    exact h;
}
CPP

# A call owes the callee's existential precondition, and nothing about `x`
# makes `x - 1u` below ten.
reject call_without_witness "call-site precondition for 'caller -> predecessor' is not proven" <<'CPP'
verified unsigned predecessor(unsigned x)
    expects (exists (unsigned y) { Eq<unsigned>(x, y + 1u) && y < 10u })
    ensures (result + 1u == x)
{
    return x - 1u;
}
verified unsigned caller(unsigned x) ensures (result + 1u == x) { return predecessor(x); }
CPP

# Malformed: no binder, and a binder over a type with no stated inhabitants.
reject no_binder 'exists requires at least one binder' <<'CPP'
law empty(unsigned x) proves (exists () { Eq<unsigned>(x, x) });
CPP
reject structured_binder "quantifier binder type 'P' is not modeled" <<'CPP'
struct P { unsigned a; };
law structured(unsigned x) proves (exists (P p) { Eq<unsigned>(p.a, x) });
CPP

# SPEC: LOOP-005
# An existential loop invariant that no value satisfies does not hold on entry.
reject in_an_invariant 'does not hold on entry' <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == x) {
    while (x == 1u) invariant (exists (unsigned y) { Eq<unsigned>(y, y + 1u) }) { }
    return x;
}
CPP

# A witness about the loop-carried version cannot identify it with the
# entry snapshot. Keep the two dependent calls and all their obligations.
reject stale_snapshot "return path 'drain path 1' does not satisfy its contract" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified auto down(const unsigned n, const Below<n> i) -> Below<n>
    ensures (result == 0u)
    decreases (@N(i))
{
    if (i == 0u)
        return i;
    return down(n, i - 1u);
}
verified void drain(const unsigned n, unsigned& i)
    expects (i < n)
    ensures (i == 0u && i == old(i))
    decreases (@N(i))
{
    while (i > 0u)
        invariant (i < n && exists (unsigned x, unsigned y) { x + 37u == y && y == i })
        decreases (@N(i))
    {
        i = down(n, down(n, i - 1u));
    }
}
CPP

# An existential whose body is undefined at every value of its binders is not
# defined (SPECEXPR-002): as a premise it would hold of nothing, so the
# implication would follow vacuously from the undefined division.
reject premise_undefined_everywhere "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned y)
    ensures ((exists (unsigned x) { Eq<unsigned>(x, 7u / y) && y == 0u }) ==> result == 0u)
{
    return 1u;
}
CPP
reject law_premise_undefined_everywhere "law 'hidden' is not proven" <<'CPP'
law hidden(unsigned y) proves ((exists (unsigned x) { Eq<unsigned>(x, 7u / y) && y == 0u }) ==> Eq<unsigned>(1u, 0u));
CPP

echo 'existentials without a witness, with an escaping witness, or malformed are refused'
