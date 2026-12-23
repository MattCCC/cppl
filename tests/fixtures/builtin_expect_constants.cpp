// Every integer constant expression is an expectation `__builtin_expect` takes:
// a named constant, an enumerator, a size, a computation of constants, a
// template argument and a call of a constant function. None changes the value.
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

constexpr long kLikely = 1;
enum Hint { kRare = 0, kUsual = 1 };
enum class Weight : long { kHeavy = 3 };

struct Hints {
    static constexpr int kDefault = 1;
    int stated;
};
constexpr Hints kHints{2};

constexpr long next(int x) {
    return x + 1;
}

constexpr int sum_to(int count) {
    int total = 0;
    for (int index = 0; index < count; ++index) {
        total += index;
    }
    return total > 5 ? total : -total;
}

constexpr int halvings(int x) {
    if (x < 2) {
        return 0;
    }
    return 1 + halvings(x / 2);
}

verified int sign(int x)
    ensures (result == (x > 0 ? 1 : 0))
{
    if (likely(x > 0)) {
        return 1;
    }
    if (unlikely(x == 0)) {
        return 0;
    }
    return 0;
}

verified long named(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kLikely);
}

verified long enumerated(int x)
    ensures (result == x)
{
    return __builtin_expect(__builtin_expect(x, kUsual), static_cast<long>(Weight::kHeavy));
}

verified long measured(int x)
    ensures (result == x)
{
    return __builtin_expect(x, sizeof(x) == 4);
}

verified long computed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, -(3 * 4 - 12) + (1 << 30));
}

verified long member(int x)
    ensures (result == x)
{
    return __builtin_expect(x, Hints::kDefault + kHints.stated);
}

verified long local(int x)
    ensures (result == x)
{
    const int constant = 7;
    return __builtin_expect(x, constant);
}

verified long unread(int x, int y)
    ensures (result == x)
{
    return __builtin_expect(x, true || y > 0);
}

verified long called(int x)
    ensures (result == x)
{
    return __builtin_expect(x, next(0) + sum_to(4) + halvings(64));
}

template <long H, class... T>
verified long parameter(int x)
    ensures (result == x)
{
    return __builtin_expect(x, H - 1) + __builtin_expect(0, sizeof...(T));
}

verified int stated(int x)
    expects (__builtin_expect(x < 100, 2 - 1))
    ensures (__builtin_expect(result == x + 1, kUsual))
{
    return x + 1;
}

int main() {
    const bool kept = named(3) == 3 && enumerated(4) == 4 && measured(5) == 5 && computed(-6) == -6 && member(7) == 7 &&
                      local(8) == 8 && unread(9, 0) == 9 && called(10) == 10 && parameter<1>(11) == 11 &&
                      parameter<2, int, long>(12) == 12;
    return kept && sign(5) == 1 && sign(-5) == 0 && stated(13) == 14 ? 0 : 1;
}
