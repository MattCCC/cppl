// SPEC: FLOAT-004, CONSTRUCT-002
// A floating construct this implementation does not lower is refused by name,
// on a target whose `float` and `double` are otherwise modeled: a floating `?:`
// a ghost holds, `long double`, and a call into `<cmath>` or `<cfenv>`,
// which reads or changes the floating-point environment or computes outside
// the core's operations. A literal outside its type's range, which makes the
// program ill-formed and which Clang reads as an infinity, is refused too. The
// accepted counterparts are `fixtures/floating_values.cpp`, driven by
// `e2e/floating_values.sh`, and `fixtures/floating_forms.cpp`, driven by
// `e2e/floating_forms.sh`.

#include <cfenv>
#include <cmath>

verified double chosen(bool b)
    ensures (true)
{
    ghost double kept = b ? 1.0 : 2.0;
    return 1.0;
}

verified long double extended()
    ensures (true)
{
    return 1.0L;
}

verified double root(double x)
    ensures (true)
{
    return std::sqrt(x);
}

verified double fused(double x, double y, double z)
    ensures (true)
{
    return std::fma(x, y, z);
}

verified int rounding()
    ensures (true)
{
    return std::fegetround();
}

verified double huge()
    ensures (true)
{
    return 1e999;
}
