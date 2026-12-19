// SPEC: FLOAT-001, FLOAT-002, FLOAT-003
// What the forms `fixtures/floating_forms.cpp` accepts cannot let through. A
// claim false of the value a form gives is refused: a member left out is +0, not
// its neighbour's initializer; a NaN is other than a zero; an update by a
// `double` is neither computed in `float` nor by a truncated operand; a constant
// holds its own value; and a payload that may be a NaN need not equal itself.
// An operation such a form performs owes what C++ leaves undefined of it: an
// update converted back to a type that may not hold the result, and the
// conversion of a braced element. Driven by `negative/floating_forms.sh`.

#include <optional>

constexpr double kHalf = 0.5;

struct Reading {
    double value = 1.5;
    float weight;
};

verified double omitted()
    ensures (result == 3.0)
{
    Reading reading{};
    return reading.value + reading.weight;
}

verified double constants()
    ensures (result == 0.25)
{
    return kHalf;
}

verified bool nonzero(double x)
    ensures (result == (x < 0.0 || x > 0.0))
{
    return x;
}

verified int scaled()
    ensures (result == 7)
{
    int n = 7;
    n *= 1.5;
    return n;
}

verified double braced()
    ensures (result == 1.0)
{
    double total{};
    return total;
}

verified bool held(double x)
    ensures (result)
{
    std::optional<double> kept = x;
    return *kept == x;
}

verified bool remembered()
    ensures (result)
{
    thread_local double last = 0.25;
    return last == 0.25;
}

verified int converted_back(int n)
    ensures (true)
{
    n *= 1.5;
    return n;
}

verified float rounded_back(float f)
    ensures (true)
{
    f += 1e300;
    return f;
}

// SPEC: EXCEPTCONCUR-008. Even an exact type match does not permit
// reading a floating-point handler parameter in verified code.
verified double handled(double x)
    ensures (!(result <= 0.0))
{
    try {
        if (x <= 0.0) {
            throw 0.5;
        }
    } catch (double thrown) {
        return thrown;
    }
    return x;
}
