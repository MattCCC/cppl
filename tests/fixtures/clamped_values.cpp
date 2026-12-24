// `std::clamp` over one integer type in a verified body: the value [alg.clamp]
// states, from a trusted summary, and its precondition `!(hi < lo)` owed where
// each call is evaluated (SPEC.md STDOBL-043, STDMODEL-010; TRUST.md
// TCB-LIB-015). Driven by e2e/clamped_values.sh; negative/clamped_values.sh
// refuses the twins in fixtures/negative/clamped_values_false_claims.cpp, the
// forms in fixtures/negative/clamped_values_refusals.cpp and the lookalike in
// fixtures/negative/clamped_values_lookalike.cpp.
#include <algorithm>
#include <cstdio>

constexpr int kWidest = 8;

// Each of the three outcomes, from bounds a precondition orders.
verified int clamped(int value, int low, int high)
    expects (low <= high)
    ensures (result >= low && result <= high && (value < low ==> result == low) && (value > high ==> result == high) &&
             (value >= low && value <= high ==> result == value))
{
    return std::clamp(value, low, high);
}

// A loop whose condition is bounded by a clamp of what was asked for.
verified int steps_for(int requested)
    ensures (result >= 0 && result <= kWidest)
{
    int steps = 0;
    while (steps < std::clamp(requested, 0, kWidest))
        invariant (steps >= 0 && steps <= kWidest)
        decreases (static_cast<unsigned>(kWidest - steps))
    {
        steps += 1;
    }
    return steps;
}

// Over `long long`, into a local.
verified long long bounded(long long value)
    ensures (result >= -1000LL && result <= 1000LL)
{
    const long long within = std::clamp(value, -1000LL, 1000LL);
    return within;
}

// Over `unsigned`, where the lower bound is the type's least value.
verified unsigned percent(unsigned value)
    ensures (result <= 100u && (value <= 100u ==> result == value))
{
    return std::clamp(value, 0u, 100u);
}

// At a type named for it, each `int` argument converted as overload
// resolution converts it, and the result narrowed back.
verified int widened(int value)
    ensures (result >= -5 && result <= 5)
{
    return static_cast<int>(std::clamp<long long>(value, -5, 5));
}

// A clamp of a clamp, each owing its own bounds.
verified int narrowed(int value)
    ensures (result >= 2 && result <= 5)
{
    return std::clamp(std::clamp(value, 0, 10), 2, 5);
}

int main() {
    std::printf("%d %d %d %d %lld %lld %u %u %d %d %d\n", clamped(-4, 0, 3), clamped(2, 0, 3), clamped(9, 0, 3),
                steps_for(12), bounded(-5000LL), bounded(7LL), percent(250u), percent(42u), widened(-9), narrowed(-1),
                narrowed(4));
    return steps_for(3) == 3 && steps_for(-2) == 0 ? 0 : 1;
}
