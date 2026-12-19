// SPEC: EXPR-015, EXPR-029, ARITH-009, COVERAGE-071, COVERAGE-072
verified unsigned lost_nested_write(bool active, bool high, unsigned& x)
    ensures (x == old(x))
{
    auto set = [&x](auto v) {
        x = v;
        return x;
    };
    unsigned value = active ? (high ? set(8u) : set(3u)) : 0u;
    return value;
}

verified unsigned swapped_test(bool left, unsigned& x)
    ensures (result == x)
{
    auto visit = [&x](unsigned value) {
        x = value;
        return value == 11u;
    };
    if (left ? visit(11u) : visit(23u)) {
        return 23u;
    }
    return 11u;
}

verified bool zero_on_route(bool skip, unsigned d)
    ensures (result == result)
{
    auto test = [](unsigned n) {
        return 7u % n < n;
    };
    return skip || (d == 0u && test(d));
}

verified unsigned reset_private_state(bool run, bool first)
    ensures (result == 3u)
{
    auto next = [i = 2u](unsigned step) mutable {
        i += step;
        return i;
    };
    unsigned seen = 0u;
    seen = run ? (first ? next(1u) : next(2u)) : 0u;
    return next(1u);
}

verified bool dropped_negation(bool enabled)
    ensures (result == enabled)
{
    auto visit = []() {
        return false;
    };
    return !(enabled && !visit());
}

int main() {}
