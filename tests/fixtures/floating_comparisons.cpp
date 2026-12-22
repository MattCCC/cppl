// SPEC: FLOAT-001, FLOAT-002
// IEEE equality is reflexive only after excluding NaN. It identifies the
// two signs of zero without identifying their bit patterns.
#include <cmath>

verified double known_number(double x)
    expects (!std::isnan(x))
    ensures (result == x)
{
    return x;
}

verified float ordered_left(float x, float y)
    expects (x < y)
    ensures (result == x)
{
    return x;
}

verified double ordered_right(double x, double y)
    expects (x <= y)
    ensures (result == y)
{
    return y;
}

verified float equal_operand(float x, float y)
    expects (x == y)
    ensures (result == x)
{
    return x;
}

verified bool swapped(double x, double y)
    expects (x == y)
    ensures (result)
{
    return y == x;
}

verified bool different(float x, float y)
    expects (x != y)
    ensures (result)
{
    return y != x;
}

verified double chained(double x, double y, double z)
    expects (x == y && y == z)
    ensures (result == x)
{
    return z;
}

verified double lower(double x, double lo)
    expects (!std::isnan(x) && !std::isnan(lo))
    ensures (result >= lo)
{
    return x < lo ? lo : x;
}

verified float clamp_both(float x, float lo, float hi)
    expects (!std::isnan(x) && lo <= hi)
    ensures (lo <= result && result <= hi)
{
    if (x < lo) {
        return lo;
    }
    if (hi < x) {
        return hi;
    }
    return x;
}

verified double guarded(double x, double lo)
    expects (!std::isnan(lo))
    ensures (std::isnan(x) || result >= lo)
{
    if (x < lo) {
        return lo;
    }
    return x;
}

verified double disjunctive(double x, double lo)
    ensures (result >= lo || std::isnan(x) || std::isnan(lo))
{
    if (x < lo) {
        return lo;
    }
    return x;
}

verified bool converse(double x, double y)
    expects (!std::isnan(x) && !std::isnan(y))
    ensures (!(x <= y) ==> result)
{
    return y < x;
}

int main() {
    return known_number(-0.0) == 0.0 && ordered_left(1, 2) == 1 && ordered_right(2, 2) == 2 &&
                   equal_operand(-0.0f, 0.0f) == 0 && swapped(0.0, -0.0) && different(2, 3) && chained(4, 4, 4) == 4 &&
                   lower(1, 2) == 2 && clamp_both(8, 1, 3) == 3 && clamp_both(2, 1, 3) == 2 && guarded(4, 2) == 4 &&
                   disjunctive(0, 3) == 3 && converse(2, 1)
               ? 0
               : 1;
}
