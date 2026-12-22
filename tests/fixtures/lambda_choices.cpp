// SPEC: EXPR-015, EXPR-029, COVERAGE-071, COVERAGE-072
verified bool conditional_operand(int x)
    expects (x >= 0 && x < 100)
    ensures (result)
{
    auto small = [](int v) {
        return v < 100;
    };
    return x >= 0 && small(x);
}

verified bool guarded_division(unsigned d)
    ensures (result == (d != 0u))
{
    auto bounded = [](auto x) {
        return 7u % x < x;
    };
    return d != 0u && bounded(d);
}

verified bool short_circuit(bool skip, unsigned& x)
    ensures (result && (skip ==> x == old(x)) && (!skip ==> x == 9u))
{
    auto set = [&x]() {
        x = 9u;
        return true;
    };
    return skip || set();
}

verified unsigned selected(bool flag, unsigned& x)
    ensures (result == x && (flag ==> x == 3u) && (!flag ==> x == 7u))
{
    auto set = [&x](unsigned value) {
        x = value;
        return x;
    };
    return flag ? set(3u) : set(7u);
}

verified unsigned local(bool run)
    ensures ((run ==> result == 4u) && (!run ==> result == 3u))
{
    auto next = [i = 2u]() mutable {
        return ++i;
    };
    unsigned first = run ? next() : 0u;
    return next();
}

verified unsigned choose_once(unsigned x)
    ensures (result == x + 1u)
{
    auto test = [&x]() {
        ++x;
        return x == 0u;
    };
    unsigned answer = 0u;
    answer = test() ? [&x]() {
        return x;
    }()
                    : x;
    return answer;
}

int main() {
    unsigned x = 2u;
    return conditional_operand(3) && !guarded_division(0u) && guarded_division(4u) && short_circuit(true, x) &&
                   x == 2u && short_circuit(false, x) && x == 9u && selected(true, x) == 3u && x == 3u &&
                   selected(false, x) == 7u && x == 7u && local(false) == 3u && local(true) == 4u &&
                   choose_once(1u) == 2u && choose_once(~0u) == 0u
               ? 0
               : 1;
}
