// SPEC: FLOAT-001, FLOAT-002, FLOAT-003
// What the orders in scope decide of floating values no literal bounds,
// compiled with `-ffp-contract=off`. A comparison that holds is of two numbers,
// so it excludes the one that reverses it, however many terms lie between; a
// path whose conditions contradict each other is taken by no value, a NaN
// included; and `-x` is a NaN or an infinity only where `x` is, so it is
// defined for every `x`. The refused counterparts are
// `negative/floating_orders.cpp`, driven by `negative/floating_orders.sh`.

#include <cstdio>

verified double negated(double x)
    ensures (true)
{
    return -x;
}

verified float restored(float x)
    ensures (true)
{
    return -(-x);
}

verified bool below(double x, double low)
    expects (low <= x)
    ensures (!result)
{
    return x < low;
}

verified bool reversed(double x, double y, double z)
    expects (x < y && y <= z)
    ensures (!result)
{
    return z <= x;
}

verified bool reached(float x, float y, float z)
    expects (x <= y && y < z && z <= 1.0f)
    ensures (result)
{
    return x < 2.0f;
}

// Only a NaN is not at most itself, and `x == x` says that `x` is none.
verified bool itself(double x)
    expects (x == x)
    ensures (result)
{
    return x <= x;
}

// Nothing below 1 fails to be below 2, so the third value is never returned.
verified int band(double x)
    ensures (result != 3)
{
    if (x < 1.0) {
        if (x < 2.0) {
            return 1;
        }
        return 3;
    }
    return 2;
}

verified int apart(double x, double y)
    ensures (result == 0)
{
    if (x < y) {
        if (y <= x) {
            return 1;
        }
    }
    return 0;
}

int main() {
    std::printf("%.2f %.2f\n", negated(1.5), static_cast<double>(restored(2.5F)));
    std::printf("%d %d %d %d\n", below(2.0, 1.0) ? 1 : 0, reversed(1.0, 2.0, 3.0) ? 1 : 0,
                reached(0.5F, 0.75F, 0.875F) ? 1 : 0, itself(1.0) ? 1 : 0);
    std::printf("%d %d %d %d\n", band(0.5), band(1.5), apart(1.0, 2.0), apart(2.0, 1.0));
}
