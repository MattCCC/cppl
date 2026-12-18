// SPEC: EXPR-029, CLASS-015, COVERAGE-071, COVERAGE-072
verified unsigned wrong(unsigned x)
    ensures (result == x)
{
    auto add = [](unsigned a, unsigned b) static { return a + b; };
    return add(x, 1u);
}

verified int overflow(int x)
    ensures (result > x)
{
    return [](int n) static { return n + 1; }(x);
}

verified unsigned stale(unsigned& x)
    ensures (x == old(x))
{
    auto update = [](auto& value) static {
        ++value;
        return value;
    };
    return update(x);
}

verified unsigned wrong_constant()
    ensures (result == 13u)
{
    auto value = []() static { return 12u; };
    return value();
}
