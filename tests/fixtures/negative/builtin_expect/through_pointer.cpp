// A call through a pointer names the pointer, or the function that returned
// it, and a conversion names nothing. What runs overflows in each.
constexpr int hint(int x) {
    return __builtin_is_constant_evaluated() ? 1 : 2147483647 + x;
}

using Hint = int (*)(int);
constexpr Hint kHint = &hint;

constexpr Hint pick(int) {
    return &hint;
}

struct Wide {
    int value;
    constexpr operator long() const {
        return hint(value);
    }
};
constexpr Wide kWide{1};

verified long pointed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kHint(1));
}

verified long returned(int x)
    ensures (result == x)
{
    return __builtin_expect(x, pick(0)(1));
}

verified long converted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kWide);
}

int main() {
    return static_cast<int>(pointed(0) + returned(0) + converted(0));
}
