// SPEC: EQ-001, EQ-006, EQ-007, FLOAT-001, FLOAT-002
// Formal equality of floating values, compiled with `-ffp-contract=off`:
// `Eq<double>(a, b)` states that the two are one value, a NaN and the sign of a
// zero included, which C++'s `==` states of neither. A function returning what
// it was given states so of every value; what is known of one of two equal
// values is known of the other; and an operation of equal operands gives equal
// results. The refused counterparts are
// `negative/twins/floating_equalities.cpp`, driven by
// `negative/floating_equalities.sh`.

#include <cstdio>
#include <limits>

verified double kept(double x)
    ensures (Eq<double>(result, x))
{
    return x;
}

verified float chosen(bool first, float x, float y)
    ensures ((first ==> Eq<float>(result, x)) && (!first ==> Eq<float>(result, y)))
{
    if (first) {
        return x;
    }
    return y;
}

verified double raised(double x)
    expects (x >= 0.0 && x <= 1.0)
    ensures (Eq<double>(result, x + 1.0))
{
    return x + 1.0;
}

// The value a call returns is compared as the argument it equals.
verified bool below(double x)
    expects (x < 1.0)
    ensures (result)
{
    return kept(x) < 2.0;
}

// What a premise states of `x` is known of `y`.
verified bool carried(double x, double y)
    expects (Eq<double>(x, y) && x < 1.0)
    ensures (result)
{
    return y < 2.0;
}

// An equality of floating values in scope keeps no fact of integers from use.
verified unsigned scaled(double x, double y, unsigned a, unsigned b)
    expects (Eq<double>(x, y) && a <= 100u && b <= 100u)
    ensures (result <= 10000u)
{
    return a * b;
}

law equal_values_compare_alike(double x, double y, double z)
    proves (Eq<double>(x, y) ==> (x < z <==> y < z));

int main() {
    const double nan = kept(std::numeric_limits<double>::quiet_NaN());
    std::printf("%.1f %d %.1f %.1f\n", kept(-0.0), nan != nan, static_cast<double>(chosen(true, 1.5F, 2.5F)),
                static_cast<double>(chosen(false, 1.5F, 2.5F)));
    std::printf("%.2f %d %d %u\n", raised(0.25), below(0.5), carried(0.5, 0.5), scaled(0.5, 0.5, 12u, 11u));
}
