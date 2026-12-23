// C++ leaves open how a floating-point operation rounds, so one need not give
// in the call what it gives in a constant expression. The sum overflows where
// what it adds is rounded to one, and a floating constant is no integer one.
constexpr double kRatio = 1.0;

verified long rounded(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 2147483647 + static_cast<int>(1 + 0.2 - 0.1 - 0.1));
}

verified long truncated(int x)
    ensures (result == x)
{
    return __builtin_expect(x, static_cast<int>(kRatio));
}

verified long fractional(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1.0);
}

int main() {
    return static_cast<int>(rounded(0) + truncated(0) + fractional(0));
}
