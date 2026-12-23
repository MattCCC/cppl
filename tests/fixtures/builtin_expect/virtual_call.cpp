// The expectation of negative/builtin_expect/virtual_call.cpp with a function
// that is not virtual, so the one the call names is the one that runs.
constexpr int hint(int x) {
    return __builtin_is_constant_evaluated() ? 1 : 2147483647 + x;
}

struct Base {
    constexpr int stated() const {
        return 1;
    }
};
struct Derived final : Base {
    constexpr int stated() const {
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
