// SPEC: FLOAT-001, FLOAT-002
#include <cmath>

verified double unchecked(double x)
    ensures (result == x)
{
    return x;
}

verified double missing_left(double x, double lo)
    expects (!std::isnan(lo))
    ensures (result >= lo)
{
    return x < lo ? lo : x;
}

verified double missing_right(double x, double lo)
    expects (!std::isnan(x))
    ensures (result >= lo)
{
    return x < lo ? lo : x;
}

verified bool failed_order(double x, double y)
    expects (!(x <= y))
    ensures (result)
{
    return !std::isnan(x);
}

verified bool unequal(double x, double y)
    expects (x != y)
    ensures (result)
{
    return !std::isnan(y);
}

verified double too_strict(double x, double lo)
    expects (!std::isnan(x) && !std::isnan(lo))
    ensures (result > lo)
{
    return x < lo ? lo : x;
}

verified double disjunctive_strict(double x, double lo)
    ensures (result > lo || std::isnan(x) || std::isnan(lo))
{
    if (x < lo) {
        return lo;
    }
    return x;
}

int main() {
    return 0;
}
