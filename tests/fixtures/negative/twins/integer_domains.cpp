// SPEC: CXXTYPE-012
// The twin of integer_domains.cpp: without its precondition, predecessor(0u)
// is 4294967295u while @N(0u) - 1 is no natural number.
// The proof-only mathematical integers @Z and @N (SPEC.md 19.1): exact
// arithmetic with no machine width, related to machine values only through the
// exact conversions @Z(x) and @N(x), and erased from the program entirely.

// No machine type has a successor for every value; @Z does.
law successor_is_greater()
    proves (forall (@Z z) { z < z + 1 });

law sum_commutes(@Z a, @Z b)
    proves (a + b == b + a);

// A constant past every machine width is an exact value.
law past_every_width()
    proves (forall (@Z z) { z + 9223372036854775807 - 9223372036854775807 == z });

law negation_cancels(@Z a)
    proves (-a + a == 0);

law remainder_is_bounded()
    proves (forall (@Z a) { a % 2 < 2 });

law exact_sum(int x, int y)
    proves (@Z(x) + @Z(y) - @Z(y) == @Z(x));

law some_integer()
    proves (exists (@Z z) { z + 1 == 6 });

// A natural number is nonnegative, and its quotient by two does not exceed it.
law naturals_are_nonnegative()
    proves (forall (@N n) { @Z(n) >= 0 });

law natural_successor()
    proves (forall (@N n) { n < n + 1 });

law natural_halves()
    proves (forall (@N n) { n / 2 <= n });

law natural_of_nonnegative()
    proves (forall (@Z z) { z >= 0 ==> @N(z) + 1 > 0 });

proof sum_commutes_by_computation(@Z x, @Z y)
    proves (x + y == y + x)
{
    refl;
}

// The precondition states, over @Z, that the machine sum is representable.
verified int add(int a, int b)
    expects (@Z(a) + @Z(b) <= 2147483647 && @Z(a) + @Z(b) >= -2147483648)
    ensures (@Z(result) == @Z(a) + @Z(b))
{
    return a + b;
}

// An unsigned sum wraps: its exact value is never more than the operands'.
verified unsigned wrapped(unsigned a, unsigned b)
    ensures (@Z(result) <= @Z(a) + @Z(b))
{
    return a + b;
}

verified unsigned predecessor(unsigned a)
    ensures (@N(result) == @N(a) - 1)
{
    return a - 1u;
}

// Ghost state of a domain exists only for the proof.
verified unsigned doubled(unsigned a)
    expects (a < 1000u)
    ensures (@Z(result) == @Z(a) * 2)
{
    ghost @Z before = @Z(a);
    return a * 2u;
}

int main() {
    return add(1, 2) == 3 && wrapped(1u, 2u) == 3u && predecessor(3u) == 2u && doubled(2u) == 4u ? 0 : 1;
}
