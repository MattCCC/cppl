// The expectations of negative/builtin_expect/floating_point.cpp, two computed
// as constants alone and named in the call and one written as an integer.
constexpr double kRatio = 1.0;
constexpr int kRounded = 2147483646 + static_cast<int>(1 + 0.2 - 0.1 - 0.1);
constexpr int kTruncated = static_cast<int>(kRatio);

verified long rounded(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kRounded);
}

verified long truncated(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kTruncated);
}

verified long fractional(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1);
}

int main() {
    return static_cast<int>(rounded(0) + truncated(0) + fractional(0));
}
