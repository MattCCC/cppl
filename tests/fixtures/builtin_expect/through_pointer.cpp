// The expectations of negative/builtin_expect/through_pointer.cpp, each
// computed as a constant alone and named in the call.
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

constexpr int kPointed = kHint(1);
constexpr int kReturned = pick(0)(1);
constexpr long kConverted = kWide;

verified long pointed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kPointed);
}

verified long returned(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kReturned);
}

verified long converted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kConverted);
}

int main() {
    return static_cast<int>(pointed(0) + returned(0) + converted(0));
}
