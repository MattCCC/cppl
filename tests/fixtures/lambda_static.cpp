// SPEC: EXPR-029, CLASS-015, COVERAGE-071, COVERAGE-072
verified unsigned twice(unsigned x)
    ensures (result == x + x)
{
    auto add = [](unsigned a, unsigned b) static {
        return a + b;
    };
    return add(x, x);
}

verified int immediate(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    return [](int n) static {
        return n + 1;
    }(x);
}

verified unsigned generic(unsigned& x)
    ensures (result == old(x) + 2u && x == result)
{
    auto update = [](auto& value, auto step) static {
        value += step;
        return value;
    };
    update(x, 1u);
    return update(x, 1);
}

verified unsigned constant()
    ensures (result == 12u)
{
    auto value = []() static {
        return 12u;
    };
    return value();
}

int main() {
    unsigned x = 5u;
    return twice(8u) == 16u && immediate(7) == 8 && generic(x) == 7u && x == 7u && constant() == 12u ? 0 : 1;
}
