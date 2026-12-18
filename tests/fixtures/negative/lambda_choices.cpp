// SPEC: EXPR-015, EXPR-029, COVERAGE-071, COVERAGE-072
verified bool bad_guard(unsigned d)
    ensures (result)
{
    auto bounded = [](auto x) { return 7u % x < x; };
    return d == 0u && bounded(d);
}

verified bool lost_effect(bool skip, unsigned& x)
    ensures (x == old(x))
{
    auto set = [&x]() {
        x = 9u;
        return true;
    };
    return skip || set();
}

verified unsigned wrong_arm(bool flag, unsigned& x)
    ensures (result == 3u)
{
    auto set = [&x](unsigned value) {
        x = value;
        return x;
    };
    return flag ? set(3u) : set(7u);
}

verified unsigned double_call(bool run)
    ensures (result == 4u)
{
    auto next = [i = 2u]() mutable { return ++i; };
    unsigned first = run ? next() : 0u;
    return next();
}

verified unsigned stale_condition(unsigned x)
    ensures (result == x)
{
    auto test = [&x]() {
        ++x;
        return x == 0u;
    };
    unsigned answer = 0u;
    answer = test() ? [&x]() { return x; }() : x;
    return answer;
}
