// SPEC: PURE-007, PURE-008, SPECEXPR-002, SPECEXPR-003, ARITH-010, GHOST-001
// Verified pure functions whose contracts state preconditions, applied in
// other specifications. Each is a definition the formal core unfolds, and
// each application owes the function's preconditions at its arguments where
// the specification is stated: a postcondition owes them at every return, a
// precondition at every call, a law and a refinement's predicate wherever
// they are claimed, a loop invariant at entry and after each iteration, a
// ghost's initializer as any call does, an argument a proof hands another
// (SPEC.md PROOF-016), and an arm of `?:` under the outcome that selects it.
// Nothing supposes them. Each definition is one return
// expression over definitions admitted before it, so unfolding it ends
// (PURE-007).
//
// `tests/negative/verified_pure_applications.sh` refuses an application
// outside the preconditions, a recursive definition, a precondition applying
// its own function, and a false claim.

#include <cstdio>

verified pure unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x)
{
    return x + x;
}

// A precondition that applies a guarded definition owes that one's too, and
// so does a body: `twice(twice(x))` is two verified calls here, and two
// applications where `quadruple` is unfolded.
verified pure unsigned quadruple(unsigned x)
    expects (twice(x) < 1000u)
    ensures (result == 4u * x)
{
    return twice(twice(x));
}

struct Meter {
    unsigned reading;

    verified pure static unsigned scaled(unsigned x)
        expects (x < 100u)
        ensures (result == 10u * x)
    {
        return 10u * x;
    }

    // A member reading its implicit object, which it hands back unchanged:
    // its definition is a function of the object's members.
    verified pure unsigned doubled() const
        expects (reading < 1000u)
        ensures (result == reading + reading)
    {
        return reading + reading;
    }

    // Applied on the implicit object, in its own class's clause.
    verified unsigned advanced() const
        expects (reading < 500u)
        ensures (result == doubled() + 1u)
    {
        return reading + reading + 1u;
    }
};

// In a postcondition.
verified unsigned use_twice(unsigned x)
    expects (x < 1000u)
    ensures (result == twice(x))
{
    return x + x;
}

// A precondition over two parameters, owed at the arguments in their order.
verified pure unsigned offset(unsigned base, unsigned step)
    expects (base < 2000u && step < 10u)
    ensures (result == base + step)
{
    return base + step;
}

verified unsigned offset_by_five(unsigned x)
    expects (x < 1500u)
    ensures (result == offset(x, 5u))
{
    return x + 5u;
}

// Under the outcome of the `?:` that selects it: owed only where `x < 1000u`.
verified unsigned twice_or_zero(unsigned x)
    ensures (result == (x < 1000u ? twice(x) : 0u))
{
    if (x < 1000u) {
        return x + x;
    }
    return 0u;
}

// In a ghost's initializer, which is a call of the body it stands in: owed
// there as any call's precondition.
verified unsigned ghost_twice(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    ghost unsigned doubled = twice(x);
    return x + x;
}

// In a precondition, which every caller owes in full.
verified unsigned halve_double(unsigned x)
    expects (twice(x) < 500u)
    ensures (result == x)
{
    return twice(x) / 2u;
}

verified unsigned through_precondition(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return halve_double(x);
}

// Members applied on a parameter passed by value, and through the class.
verified unsigned metered(Meter m)
    expects (m.reading < 100u)
    ensures (result == m.doubled() + Meter::scaled(m.reading))
{
    return m.reading * 12u;
}

// In a loop invariant, owed at entry and after each iteration.
verified unsigned counted_twice(unsigned n)
    expects (n < 100u)
    ensures (result == twice(n))
{
    unsigned i = 0u;
    unsigned total = 0u;
    while (i < n)
        invariant (i <= n && total == twice(i))
        decreases (n - i)
    {
        total = total + 2u;
        i = i + 1u;
    }
    return total;
}

// In a refinement's predicate, owed where a value enters the type.
type Small = unsigned where (twice(self) < 100u);

verified Small small_half(unsigned x)
    expects (x < 40u)
    ensures (result == x / 2u)
{
    return x / 2u;
}

// In laws, under the premise each application needs.
law twice_doubles(unsigned x)
    proves (x < 1000u ==> twice(x) == 2u * x);

law quadruple_twice(unsigned x)
    expects (x < 100u)
    proves (quadruple(x) == twice(twice(x)));

law doubled_reading(Meter m)
    proves (m.reading < 100u ==> m.doubled() < Meter::scaled(m.reading) + 1u);

// In an argument of a proof, which owes that it is defined.
pure unsigned same(unsigned x) {
    return x;
}

law same_is(unsigned x)
    proves (same(x) == x);

proof same_general(unsigned x)
    proves (same_is(x))
{
    refl;
}

law same_at_six()
    proves (same(6u) == 6u);

proof at_twice()
    proves (same_at_six())
{
    exact same_general(twice(3u));
}

int main() {
    const Meter meter{7u};
    std::printf("%u %u %u %u %u %u %u %u %u %u %u\n", twice(21u), quadruple(5u), use_twice(4u), offset_by_five(100u),
                ghost_twice(3u), twice_or_zero(5000u), through_precondition(9u), metered(meter), counted_twice(6u),
                static_cast<unsigned>(small_half(9u)), meter.advanced());
    return 0;
}
