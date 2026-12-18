// SPEC: EXPR-029, CONSTRUCT-078, COVERAGE-071, COVERAGE-072, LOOP-005
verified int mutable_lambda(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto next = [x]() mutable {
        x = x + 1;
        return x;
    };
    return next();
}

verified int invoked_init_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    return [n = x]() mutable {
        return n;
    }();
}

verified unsigned private_counter(unsigned x)
    ensures (result == x + 2u)
{
    auto next = [x]() mutable {
        return ++x;
    };
    unsigned first = next();
    unsigned second = next();
    if (first != x + 1u) {
        return 0u;
    }
    return second;
}

verified unsigned read_copy(unsigned x)
    ensures (result == x)
{
    auto read = [x]() mutable {
        return x;
    };
    return read();
}

verified unsigned generic_counter(unsigned& x)
    ensures (x == old(x) && result == old(x) + 3u)
{
    auto add = [n = x](auto delta) mutable {
        n += delta;
        return n;
    };
    add(1u);
    return add(2);
}

verified unsigned distinct(unsigned x)
    ensures (result == x + 3u)
{
    auto first = [=]() mutable {
        return ++x;
    };
    auto second = [x]() mutable {
        return ++x;
    };
    first();
    second();
    return first() + second() - x - 1u;
}

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned private_member(unsigned x)
    ensures (result == x + 2u)
{
    Pair p{x, 7u};
    auto next = [p]() mutable {
        ++p.a;
        return p.a;
    };
    next();
    return next();
}

verified unsigned through_reference(unsigned& x)
    ensures (result == old(x) + 2u && x == result)
{
    auto next = [n = x, &x]() mutable {
        ++n;
        x = n;
        return n;
    };
    next();
    return next();
}

int main() {
    unsigned x = 5u;
    return mutable_lambda(3) == 4 && invoked_init_capture(7) == 7 && private_counter(4u) == 6u && read_copy(6u) == 6u &&
                   generic_counter(x) == 8u && x == 5u && distinct(1u) == 4u && private_member(1u) == 3u &&
                   through_reference(x) == 7u && x == 7u
               ? 0
               : 1;
}
