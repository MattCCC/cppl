// The objects of negative/builtin_expect/class_object.cpp as constants, which
// the calls read and do not make.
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

constexpr Built kBuilt(1);
constexpr Listed kListed{};
constexpr Listed kLine[2] = {};

constexpr int filled(int index) {
    const int values[2] = {};
    return kLine[index].value + values[index];
}

verified long constructed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kBuilt.value);
}

verified long listed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kListed.value);
}

verified long lined_up(int x)
    ensures (result == x)
{
    return __builtin_expect(x, filled(1));
}

int main() {
    return static_cast<int>(constructed(0) + listed(0) + lined_up(0));
}
