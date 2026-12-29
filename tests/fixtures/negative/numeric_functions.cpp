// SPEC: FLOAT-001, FLOAT-003, STDOBL-043, ARITH-010
// What the numeric functions of the standard library do not give. A magnitude is
// at least zero of a number only, and an integer's is owed to be a value of its
// type; the greatest and the clamp of floating values owe that none is a NaN; a
// finite value may still overflow where it is doubled; and a comparison of a
// magnitude admits both signs. Driven by `negative/numeric_functions.sh`; the
// accepted counterpart is `fixtures/numeric_functions.cpp`.

#include <algorithm>
#include <cmath>
#include <cstdlib>

verified double size(double x)
    ensures (result >= 0.0)
{
    return std::fabs(x);
}

verified double kept(double x)
    ensures (!std::isnan(result))
{
    return x;
}

verified double positive(double x)
    expects (std::fabs(x) <= 1.0)
    ensures (result >= 0.0)
{
    return x;
}

verified double doubled(double x)
    expects (std::isfinite(x))
    ensures (true)
{
    return x * 2.0;
}

verified int steps(int from)
    ensures (true)
{
    return std::abs(from);
}

verified double larger(double a, double b)
    ensures (true)
{
    return std::max(a, b);
}

verified double limited(double x)
    ensures (true)
{
    return std::clamp(x, 0.0, 1.0);
}

// A function of the program named as a classification of the library is not
// the library's: it may answer anything, so a call to it is a call to an
// unverified function and no model stands for it.
namespace mine {
bool isnan(double) {
    return true;
}
} // namespace mine

verified bool own_classification(double x)
    expects (x == 1.0)
    ensures (!result)
{
    return mine::isnan(x);
}
