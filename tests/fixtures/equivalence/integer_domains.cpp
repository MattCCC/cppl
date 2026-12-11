// Equivalence fixture: its program must be the text and the code of
// `integer_domains.reference.cpp`, its erasure by hand (SPEC.md ERASE-001,
// CXXTYPE-004, CXXTYPE-013, Annex M).
//
// The mathematical integers @Z and @N (SPEC.md 19.1; RFC 0025). Every domain
// below is in a Law, a contract clause or a ghost declaration, all of which
// leave the program, so nothing of @Z or @N is computed, stored or declared
// when it runs. The refusals are `negative/integer_domains.sh`.

#include <cstdio>

law successor_is_greater()
    proves (forall (@Z z) { z < z + 1 });

law naturals_are_nonnegative()
    proves (forall (@N n) { @Z(n) >= 0 });

verified int add(int a, int b)
    expects (@Z(a) + @Z(b) <= 2147483647 && @Z(a) + @Z(b) >= -2147483648)
    ensures (@Z(result) == @Z(a) + @Z(b))
{
    return a + b;
}

verified unsigned predecessor(unsigned a)
    expects (a > 0u)
    ensures (@N(result) == @N(a) - 1)
{
    ghost @N before = @N(a);
    return a - 1u;
}

int main() {
    std::printf("%d %u\n", add(40, 2), predecessor(42u));
    return 0;
}
