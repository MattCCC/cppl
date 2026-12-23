// The expectation of negative/builtin_expect/default_argument.cpp with the
// argument written in the call.
constexpr int hint(int x) {
    return __builtin_is_constant_evaluated() ? 1 : 2147483647 + x;
}

constexpr int defaulted(int x) {
    return x;
}
constexpr int defaulted(int x = hint(1));

verified long supplied(int x)
    ensures (result == x)
{
    return __builtin_expect(x, defaulted(1));
}

int main() {
    return static_cast<int>(supplied(0));
}
