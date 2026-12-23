// An expectation whose evaluation overflows is no constant expression, though a
// value can be computed for it.
verified long added(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 2147483647 + 1);
}

verified long negated(int x)
    ensures (result == x)
{
    return __builtin_expect(x, -(-2147483647 - 1));
}

verified long shifted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1 << 40);
}

template <int H>
verified long doubled(int x)
    ensures (result == x)
{
    return __builtin_expect(x, H * 2);
}

int main() {
    return static_cast<int>(added(0) + negated(0) + shifted(0) + doubled<1>(0) + doubled<2000000000>(0));
}
