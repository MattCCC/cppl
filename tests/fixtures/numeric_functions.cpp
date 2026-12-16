// SPEC: FLOAT-001, FLOAT-003, STDOBL-043, ARITH-010
// The numeric functions and constants of the standard library, compiled with
// `-ffp-contract=off`: what a floating value is classified as, a number's
// magnitude, the least, the greatest and the clamp of floating values, and the
// constants of `std::numeric_limits`. A magnitude of an integer owes that its
// type holds it, and a comparison of floating values that none is a NaN. In a
// contract a classification is the core's own, and a magnitude is stated by the
// comparison that reads it. The refused counterparts are
// `negative/numeric_functions.cpp`, driven by `negative/numeric_functions.sh`.

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>

verified double number_or_zero(double x)
    ensures (!std::isnan(result))
{
    if (std::isnan(x)) {
        return 0.0;
    }
    return x;
}

// A finite value lies between the bounds of its type, so half of one is defined.
verified double halved(double x)
    expects (std::isfinite(x) && x >= 0.0)
    ensures (result >= 0.0)
{
    return x / 2.0;
}

verified double size(double x)
    expects (!std::isnan(x))
    ensures (result >= 0.0)
{
    return std::fabs(x);
}

verified bool near(float x)
    expects (!std::isnan(x))
    ensures (result == (std::abs(x) <= 1.0f))
{
    return std::abs(x) <= 1.0f;
}

verified int steps(int from)
    expects (from >= -100 && from <= 100)
    ensures (result >= 0 && result <= 100)
{
    return std::abs(from);
}

verified double larger(double a, double b)
    expects (a <= b)
    ensures (result >= a && result <= b)
{
    return std::max(a, b);
}

verified double limited(double x)
    expects (!std::isnan(x))
    ensures (result >= 0.0 && result <= 1.0)
{
    return std::clamp(x, 0.0, 1.0);
}

verified double greatest()
    ensures (result == 1.7976931348623157e308)
{
    return std::numeric_limits<double>::max();
}

verified int lowest()
    ensures (result < -2147483647)
{
    return std::numeric_limits<int>::min();
}

verified bool endless()
    ensures (result)
{
    return std::numeric_limits<double>::infinity() > 1e308;
}

int main() {
    std::printf("%.2f %.2f %.2f %.2f\n", number_or_zero(NAN), number_or_zero(1.5), halved(3.0), size(-2.5));
    std::printf("%d %d %d\n", near(-0.5F) ? 1 : 0, near(-1.5F) ? 1 : 0, steps(-7));
    std::printf("%.2f %.2f %.2f\n", larger(1.0, 2.0), limited(-3.0), limited(0.25));
    std::printf("%d %d %d\n", greatest() > 1e308 ? 1 : 0, lowest() < 0 ? 1 : 0, endless() ? 1 : 0);
    return 0;
}
