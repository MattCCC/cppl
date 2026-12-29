// A linkage block declares what it holds into the scope around it, so the
// standard library read inside `extern "C++"` is the standard library still:
// its `clamp` keeps the value in the range.
extern "C++" {
#include <algorithm>
}

verified int true_clamp_read_in_a_linkage_block(int value)
    ensures (result >= 0 && result <= 9)
{
    return std::clamp(value, 0, 9);
}

verified int true_clamp_keeps_a_value_in_the_range(int value)
    expects (value >= 0 && value <= 9)
    ensures (result == value)
{
    return std::clamp(value, 0, 9);
}

verified int false_clamp_keeps_every_value(int value)
    ensures (result == value)
{
    return std::clamp(value, 0, 9);
}
