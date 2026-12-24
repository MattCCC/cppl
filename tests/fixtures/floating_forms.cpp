// SPEC: FLOAT-001, FLOAT-003, FLOAT-004, CONSTRUCT-044, CONSTRUCT-106, CONSTRUCT-107, COVERAGE-012
// Floating values wherever a scalar is initialized, held, converted or updated,
// compiled with `-ffp-contract=off`: a member an initializer leaves out is +0
// and one with a default member initializer takes it; a constructor, a braced
// initializer, a named constant, a `static` constant, a thread-local variable, a
// lambda's captures, a thrown object, an optional's payload, a vector's
// elements, a range-based for and a ghost hold the value they are given. An
// update is computed in the type C++ computes it in and converted back: a
// `float` updated by a `double` in `double`, an `int` by a `double` in `double`
// and truncated. A floating value converts to `bool` as whether it is other
// than a zero, which a NaN is; a `<=>` of two, tested against literal 0, is the
// comparison it names. The refused counterparts are
// `negative/floating_forms.cpp`, driven by `negative/floating_forms.sh`.

#include <cstdio>
#include <optional>
#include <vector>
#if __cplusplus >= 202002L
#include <compare>
#endif

constexpr double kHalf = 0.5;
const float kStep = 0.25f;

struct Reading {
    double value = 1.5;
    float weight;
};

verified double omitted()
    ensures (result == 1.5)
{
    Reading reading{};
    return reading.value + reading.weight;
}

struct Gauge {
    double level;
    float scale = 0.5f;
    double spare;

    verified explicit Gauge(double value)
        expects (value >= 0.0 && value <= 100.0)
        ensures (level <= 100.0 && scale == 0.5f && spare == 0.0)
        : level(value), spare{}
    {}
};

verified bool constructed()
    ensures (result)
{
    Gauge gauge(1.0);
    return gauge.level <= 100.0 && gauge.scale == 0.5f;
}

verified double constants()
    ensures (result == 0.75)
{
    return kHalf + kStep;
}

verified double kept_constant()
    ensures (result == 3.0)
{
    static const double kScale = 2.0;
    return kScale * 1.5;
}

verified bool remembered(double x)
    expects (x > 0.0)
    ensures (result)
{
    thread_local double last = 0.25;
    last = x;
    return last > 0.0;
}

verified double assigned_later()
    ensures (result == 2.0)
{
    double value;
    value = 2.0;
    return value;
}

// A conversion to `bool` is `!= 0`, as a condition and as a value.
verified bool nonzero(double x)
    ensures (result == (x != 0.0))
{
    return x;
}

verified int classified(float x)
    ensures (result == (x != 0.0f ? 1 : 0))
{
    if (x) {
        return 1;
    }
    return 0;
}

// 1.0f + 0.1 is computed in `double` and rounded back to `float`.
verified float promoted()
    ensures (result == 1.1f)
{
    float f = 1.0f;
    f += 0.1;
    return f;
}

// 7 * 1.5 is 10.5 in `double`, truncated to `int`.
verified int scaled()
    ensures (result == 10)
{
    int n = 7;
    n *= 1.5;
    return n;
}

verified float stepped_by_integer()
    ensures (result == 3.5f)
{
    float f = 1.5f;
    f += 2;
    return f;
}

verified double braced()
    ensures (result == 2.0)
{
    double total{};
    const double two{2};
    total += two;
    return total;
}

verified bool captured(double x)
    expects (x > 0.0)
    ensures (result)
{
    const double base = x;
    auto above = [base, limit = 0.25](double y) {
        return base > 0.0 && y > limit;
    };
    return above(1.0);
}

// SPEC: EXCEPTCONCUR-008. Matching a double does not read the parameter.
verified double handled(double x)
    ensures (!(result <= 0.0))
{
    const double replacement = 0.5;
    try {
        if (x <= 0.0) {
            throw replacement;
        }
    } catch (double) {
        return replacement;
    }
    return x;
}

// A payload is the value it is given, and an integer is converted to it.
verified double held()
    ensures (result == 3.5)
{
    std::optional<double> first = 1.5;
    std::optional<double> second = 2;
    return *first + *second;
}

verified bool listed()
    ensures (result)
{
    std::vector<double> values{1.5, 2.5};
    values.push_back(0.5);
    values[0] = 4.0;
    return values[0] == 4.0;
}

verified bool ranged()
    ensures (result)
{
    double values[3] = {0.25, -0.75, 1.5};
    double last = 1.0;
    for (const double value : values)
        invariant (last > 0.0)
    {
        if (value > 0.0) {
            last = value;
        }
    }
    return last > 0.0;
}

verified double snapshot(double x)
    expects (x > 0.5)
    ensures (result > 0.5)
{
    ghost double before = x;
    unsigned i = 0u;
    while (i < 2u)
        invariant (i <= 2u && before > 0.5)
    {
        ++i;
    }
    return x;
}

#if __cplusplus >= 202002L
verified bool below(double a, double b)
    ensures (result == (a < b))
{
    return (a <=> b) < 0;
}

// With the 0 on the left the operands change sides.
verified bool above(float a, float b)
    ensures (result == (b < a))
{
    return 0 < (a <=> b);
}

// `unordered` is no value but `!= 0`.
verified bool differing(double a, double b)
    ensures (result == (a != b))
{
    return std::is_neq(a <=> b);
}
#else
verified bool below(double a, double b)
    ensures (result == (a < b))
{
    return a < b;
}

verified bool above(float a, float b)
    ensures (result == (b < a))
{
    return a > b;
}

verified bool differing(double a, double b)
    ensures (result == (a != b))
{
    return a != b;
}
#endif

int main() {
    // The verified-body restriction leaves ordinary C++ unchanged.
    try {
        throw 0.5;
    } catch (double thrown) {
        if (thrown != 0.5) {
            return 1;
        }
    }
    std::printf("%.2f %d %.2f %.2f %d %.2f\n", omitted(), constructed(), constants(), kept_constant(), remembered(0.5),
                assigned_later());
    std::printf("%d %d %d %d\n", nonzero(0.5), nonzero(-0.0), classified(2.0f), classified(0.0f));
    std::printf("%.2f %d %.2f %.2f\n", static_cast<double>(promoted()), scaled(),
                static_cast<double>(stepped_by_integer()), braced());
    std::printf("%d %.2f %.2f %.2f %d %d %.2f\n", captured(1.5), handled(-1.0), handled(2.0), held(), listed(),
                ranged(), snapshot(0.75));
    std::printf("%d %d %d %d\n", below(1.0, 2.0), above(1.0f, 2.0f), differing(1.0, 1.0), differing(1.0, 2.0));
    return 0;
}
