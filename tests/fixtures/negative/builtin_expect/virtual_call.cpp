// C++20: a constant expression may call a virtual function. The one the call
// names returns 1, and the one that runs overflows.
constexpr int hint(int x) {
    return __builtin_is_constant_evaluated() ? 1 : 2147483647 + x;
}

struct Base {
    constexpr virtual int stated() const {
        return 1;
    }
};
struct Derived final : Base {
    constexpr int stated() const override {
        return hint(1);
    }
};
constexpr Derived kDerived{};
constexpr const Base& kBase = kDerived;

verified long dispatched(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kBase.stated());
}

int main() {
    return static_cast<int>(dispatched(0));
}
