// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Signed operations are owed to stay in range, at the limits of the type.

constexpr int kLeast = -2147483647 - 1;
constexpr int kGreatest = 2147483647;

verified int false_increment(int x)
    ensures (result > x)
{
    return x + 1;
}

verified int true_increment_below_the_limit(int x)
    expects (x < kGreatest)
    ensures (result > x)
{
    return x + 1;
}

verified int false_increment_up_to_the_limit(int x)
    expects (x <= kGreatest)
    ensures (result > x)
{
    return x + 1;
}

verified int false_decrement_of_the_least()
    ensures (true)
{
    const int x = kLeast;
    return x - 1;
}

verified int false_negation(int x)
    ensures (true)
{
    return -x;
}

verified int true_negation_above_the_least(int x)
    expects (x > kLeast)
    ensures (result == 0 - x)
{
    return -x;
}

verified int false_absolute_value(int x)
    ensures (result >= 0)
{
    return x < 0 ? -x : x;
}

verified int true_absolute_value(int x)
    expects (x != kLeast)
    ensures (result >= 0)
{
    return x < 0 ? -x : x;
}

verified int false_least_divided_by_minus_one()
    ensures (true)
{
    const int x = kLeast;
    const int y = -1;
    return x / y;
}

verified int false_least_remainder_by_minus_one()
    ensures (true)
{
    const int x = kLeast;
    const int y = -1;
    return x % y;
}

verified int true_greatest_divided_by_minus_one()
    ensures (result == -2147483647)
{
    const int x = kGreatest;
    const int y = -1;
    return x / y;
}

verified int false_product(int a, int b)
    ensures (true)
{
    return a * b;
}

verified int true_small_product(int a, int b)
    expects (0 <= a && a <= 46340 && 0 <= b && b <= 46340)
    ensures (result >= 0)
{
    return a * b;
}

verified int false_square_just_above_the_root()
    ensures (true)
{
    const int x = 46341;
    return x * x;
}

verified int true_square_of_the_root()
    ensures (result == 2147395600)
{
    const int x = 46340;
    return x * x;
}

verified int false_sum_then_difference(int a, int b)
    ensures (result == a)
{
    return (a + b) - b;
}

verified int true_midpoint(int low, int high)
    expects (0 <= low && low <= high)
    ensures (low <= result && result <= high)
{
    return low + (high - low) / 2;
}

verified int false_midpoint_by_the_sum(int low, int high)
    expects (0 <= low && low <= high)
    ensures (low <= result && result <= high)
{
    return (low + high) / 2;
}

verified long long true_widened_sum(int a, int b)
    ensures (result - b == a)
{
    return static_cast<long long>(a) + b;
}

verified int true_postfix_increment_gives_the_old_value(int x)
    expects (x < kGreatest)
    ensures (result == x)
{
    int y = x;
    return y++;
}
