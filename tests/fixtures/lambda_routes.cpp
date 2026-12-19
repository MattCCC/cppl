// SPEC: EXPR-015, EXPR-029, COVERAGE-071, COVERAGE-072, CONSTRUCT-078
verified unsigned nested_value(bool active, bool high, unsigned& x)
    ensures ((active -> (result == (high ? 8u : 3u) && x == result)) &&
             (!active -> (result == 0u && x == old(x))))
{
    auto set = [&x](auto v) {
        x = v;
        return x;
    };
    unsigned value = active ? (high ? set(8u) : set(3u)) : 0u;
    return value;
}

verified unsigned routed_test(bool left, unsigned& x)
    ensures (result == x && (left -> x == 11u) && (!left -> x == 23u))
{
    auto visit = [&x](unsigned value) {
        x = value;
        return value == 11u;
    };
    if (left ? visit(11u) : visit(23u)) {
        return 11u;
    }
    return 23u;
}

verified bool nested_guard(bool skip, unsigned d)
    ensures (result == (skip || d != 0u))
{
    auto test = [](unsigned n) {
        return 7u % n < n;
    };
    return skip || (d != 0u && test(d));
}

verified unsigned assigned_route(bool run, bool first)
    ensures (result == (run ? (first ? 4u : 5u) : 3u))
{
    auto next = [i = 2u](unsigned step) mutable {
        i += step;
        return i;
    };
    unsigned seen = 0u;
    seen = run ? (first ? next(1u) : next(2u)) : 0u;
    return next(1u);
}

verified unsigned tested_once(bool left, unsigned& visits)
    ensures (visits == old(visits) + 1u && result == (left ? 7u : 9u))
{
    auto choose = [&visits, left]() {
        ++visits;
        return left;
    };
    auto yes = []() {
        return true;
    };
    if (choose() ? yes() : false) {
        return 7u;
    }
    return 9u;
}

verified bool negated_route(bool enabled, unsigned& calls)
    ensures (result == !enabled && calls == old(calls) + (enabled ? 1u : 0u))
{
    auto visit = [&calls]() {
        ++calls;
        return false;
    };
    return !(enabled && !visit());
}

verified unsigned guarded_test(bool run, bool first, unsigned& target)
    ensures ((run -> (target == (first ? 4u : 5u) && result == target)) &&
             (!run -> (target == old(target) && result == 0u)))
{
    auto set = [&target](unsigned value) {
        target = value;
        return false;
    };
    if (run && (first ? !set(4u) : !set(5u))) {
        return target;
    }
    return 0u;
}

int main() {
    unsigned x = 1u;
    unsigned visits = 0u;
    if (!negated_route(false, visits) || visits != 0u || negated_route(true, visits) || visits != 1u ||
        guarded_test(false, true, x) != 0u || x != 1u || guarded_test(true, true, x) != 4u || x != 4u ||
        guarded_test(true, false, x) != 5u || x != 5u)
        return 1;
    visits = 0u;
    x = 1u;
    return nested_value(false, true, x) != 0u || x != 1u || nested_value(true, true, x) != 8u || x != 8u ||
           nested_value(true, false, x) != 3u || x != 3u || routed_test(true, x) != 11u || x != 11u ||
           routed_test(false, x) != 23u || x != 23u || !nested_guard(true, 0u) || nested_guard(false, 0u) ||
           !nested_guard(false, 3u) || assigned_route(false, false) != 3u || assigned_route(true, true) != 4u ||
           assigned_route(true, false) != 5u || tested_once(true, visits) != 7u || tested_once(false, visits) != 9u ||
           visits != 2u;
}
