// A default argument is evaluated by the call and written elsewhere: this one
// overflows where the program runs it.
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
    return __builtin_expect(x, defaulted());
}

int main() {
    return static_cast<int>(supplied(0));
}
