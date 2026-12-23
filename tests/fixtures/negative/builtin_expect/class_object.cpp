// Making an object runs what its class declares: a constructor, or the
// initializers of its members, which no list that leaves them out shows. Each
// of these overflows where the program runs it.
constexpr int hint(int x) {
    return __builtin_is_constant_evaluated() ? 1 : 2147483647 + x;
}

struct Built {
    constexpr Built(int x) : value(hint(x)) {}
    int value;
};

struct Listed {
    int value = hint(1);
};

constexpr int filled(int index) {
    const Listed values[2] = {};
    return values[index].value;
}

verified long constructed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, Built(1).value);
}

verified long listed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, Listed{}.value);
}

verified long lined_up(int x)
    ensures (result == x)
{
    return __builtin_expect(x, filled(1));
}

int main() {
    return static_cast<int>(constructed(0) + listed(0) + lined_up(0));
}
