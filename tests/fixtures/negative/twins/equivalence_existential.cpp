// Refused twin of fixtures/equivalence/existential.cpp (tests/negative/refused_twins.sh): the same
// program, except that doubled_zero asks for a value whose double is odd, which
// no unsigned value has.
// Equivalence fixture: its program must be the text and the code of
// `existential.reference.cpp`, its erasure by hand (SPEC.md ERASE-001, EXISTS-002,
// Annex M).
//
// Existential quantification (SPEC.md 9, EXISTS-001 to EXISTS-003; RFC 0023).
//
// Every existential below is established by a concrete witness the kernel
// checks with its existential-introduction rule, or used by opening it with
// existential elimination, so that what follows cannot depend on which witness
// it was. Automation finds witnesses only among the terms already in scope and
// a few literals; nothing is assumed. The refusals are `negative/existential.sh`.

#include <cstdio>

pure unsigned add_one(unsigned x) {
    return x + 1u;
}

// A witness the body names: `add_one(x)` itself.
law successor_exists(unsigned x)
    proves (exists (unsigned y) { Eq<unsigned>(y, add_one(x)) });

// A literal witness: zero.
law doubled_zero(unsigned x)
    proves (exists (unsigned y) { Eq<unsigned>(y + y, 1u) });

// A witness the body fixes by an equation: `x - 1u`, for `x == y + 1u`.
law predecessor_exists(unsigned x)
    proves (Eq<unsigned>(x, 5u) -> exists (unsigned y) { Eq<unsigned>(x, y + 1u) });

// A witness in scope, under a universal and in a conjunction.
law each_bounds_itself(unsigned x)
    proves (forall (unsigned a) { exists (unsigned b) { Eq<unsigned>(b, a) && b >= a } });

// An existential premise, used by opening it: whatever the hidden witness is,
// the goal follows from its property alone.
law reversed(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) -> exists (unsigned z) { Eq<unsigned>(z + 1u, x) });

// `exact` with evidence already establishing the existential: a premise, and a
// proof declaration that states one.
proof kept(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) -> exists (unsigned y) { Eq<unsigned>(x, y + 1u) })
{
    assume h : exists (unsigned y) { Eq<unsigned>(x, y + 1u) };
    exact h;
}

proof kept_again(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) -> exists (unsigned y) { Eq<unsigned>(x, y + 1u) })
{
    exact kept(x);
}

// An existential precondition, opened in the body's obligations, and an
// existential postcondition, established with the result as its witness.
verified unsigned predecessor(unsigned x)
    expects (exists (unsigned y) { Eq<unsigned>(x, y + 1u) && y < 100u })
    ensures (exists (unsigned z) { Eq<unsigned>(result, z) && z < 100u })
{
    return x - 1u;
}

// The caller owes the precondition at its call, witnessed by `x - 1u`, and
// uses the postcondition by opening it.
verified unsigned bounded(unsigned x)
    expects (x > 0u && x < 50u)
    ensures (result < 100u)
{
    return predecessor(x);
}

int main() {
    std::printf("%u %u\n", predecessor(7u), bounded(42u));
    return 0;
}
