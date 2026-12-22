// Twins of fixtures/clamped_values.cpp claiming past what `std::clamp`
// establishes, or calling it where its bounds are not shown ordered; driven by
// negative/clamped_values.sh.
#include <algorithm>

// The bounds may be out of order: `!(hi < lo)` is owed and not shown.
verified int unordered(int value, int low, int high)
    ensures (true)
{
    return std::clamp(value, low, high);
}

// A value below the range is not returned as it is.
verified int kept(int value)
    ensures (result == value)
{
    return std::clamp(value, 0, 9);
}

// The lower bound is reached, not passed.
verified int above_low(int value)
    ensures (result >= 1)
{
    return std::clamp(value, 0, 9);
}

// A value past the upper bound is the upper bound, not the lower one.
verified int swapped(int value)
    ensures (value > 9 ==> result == 0)
{
    return std::clamp(value, 0, 9);
}

int main() {
    return unordered(1, 0, 2) + kept(3) + above_low(4) + swapped(5);
}
