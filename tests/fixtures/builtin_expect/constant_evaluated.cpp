// The expectations of negative/builtin_expect/constant_evaluated.cpp, each
// computed as a constant alone and named in the call.
#include <type_traits>

int counter = 5;

constexpr int counting() {
    if (!std::is_constant_evaluated()) {
        counter = 1;
    }
    return 0;
}

constexpr int kCounting = counting();

verified long kept(int& held)
    ensures (held == old(held) && result == 0)
{
    const long before = held;
    const long expected = __builtin_expect(before, kCounting);
    const long after = held;
    return after - expected;
}

constexpr int hint(int x) {
    return std::is_constant_evaluated() ? 1 : 2147483647 + x;
}

constexpr int known(int x) {
    return __builtin_constant_p(x) ? 1 : 2147483647 + x;
}

constexpr int through(int x) {
    return hint(x);
}

constexpr int kAsked = hint(1);
constexpr int kTested = known(1);
constexpr int kNested = through(1);

verified long asked(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kAsked);
}

verified long tested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kTested);
}

verified long nested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kNested);
}

int main() {
    return static_cast<int>(kept(counter) + asked(0) + tested(0) + nested(0)) + counter - 5;
}
