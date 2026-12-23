// C++20: a function that asks whether it is evaluated as a constant may do
// something else where the program runs it. The first writes there, so that
// `kept(counter)` returns -4 and leaves 1 in `counter`; the others overflow.
#include <type_traits>

int counter = 5;

constexpr int counting() {
    if (!std::is_constant_evaluated()) {
        counter = 1;
    }
    return 0;
}

verified long kept(int& held)
    ensures (held == old(held) && result == 0)
{
    const long before = held;
    const long expected = __builtin_expect(before, counting());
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

verified long asked(int x)
    ensures (result == x)
{
    return __builtin_expect(x, hint(1));
}

verified long tested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, known(1));
}

verified long nested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, through(1));
}

int main() {
    return static_cast<int>(kept(counter) + asked(0) + tested(0) + nested(0));
}
