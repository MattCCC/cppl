// The expectations of negative/builtin_expect/overflow.cpp with operands whose
// result their type holds.
verified long added(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 2147483646 + 1);
}

verified long negated(int x)
    ensures (result == x)
{
    return __builtin_expect(x, -(-2147483646 - 1));
}

verified long shifted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1 << 30);
}

template <int H>
verified long doubled(int x)
    ensures (result == x)
{
    return __builtin_expect(x, H * 2);
}

int main() {
    return static_cast<int>(added(0) + negated(0) + shifted(0) + doubled<1>(0) + doubled<1000000000>(0));
}
