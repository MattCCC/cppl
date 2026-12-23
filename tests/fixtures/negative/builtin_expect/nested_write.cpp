// Clang evaluates the operands of a constant from left to right, and C++ leaves
// the order open: the sum has undefined behavior, and each difference is 0 or 1.
constexpr int twice() {
    int value = 1;
    return value++ + value++;
}

constexpr int grow(int& value) {
    value = value + 1;
    return value;
}

constexpr int ordered() {
    int value = 1;
    return grow(value) - value;
}

constexpr int store(int (&values)[1]) {
    values[0] = values[0] + 1;
    return values[0];
}

constexpr int stored() {
    int values[1] = {1};
    return store(values) - values[0];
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
