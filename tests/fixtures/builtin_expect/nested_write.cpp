// The functions of negative/builtin_expect/nested_write.cpp with each write a
// statement, or an operand of a comma that is one, to a variable of its own.
constexpr int twice() {
    int value = 1;
    const int first = value++;
    const int second = value++;
    return first + second;
}

constexpr int grow(int value) {
    value = value + 1;
    return value;
}

constexpr int ordered() {
    int value = 1;
    int grown = 0;
    grown = grow(value), ++value;
    return grown - value;
}

constexpr int stored() {
    const int values[1] = {1};
    const int stored = values[0] + 1;
    return stored - values[0];
}

verified long unsequenced(int x)
    ensures (result == x)
{
    return __builtin_expect(x, twice());
}

verified long referred(int x)
    ensures (result == x)
{
    return __builtin_expect(x, ordered());
}

verified long indexed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, stored());
}

int main() {
    return static_cast<int>(unsequenced(0) + referred(0) + indexed(0));
}
