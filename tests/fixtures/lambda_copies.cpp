// SPEC: EXPR-029, CONSTRUCT-078, COVERAGE-071, COVERAGE-072
verified int copied_closure(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [x]() {
        return x;
    };
    auto other = same;
    return other();
}

verified unsigned independent(unsigned x)
    ensures (result == x + 2u)
{
    auto next = [x]() mutable { return ++x; };
    next();
    auto other = next;
    next();
    return other();
}

verified unsigned copied_twice(unsigned x)
    ensures (result == x + 3u)
{
    auto add = [n = x](auto delta) mutable {
        n += delta;
        return n;
    };
    auto b = add;
    b(1u);
    auto c = b;
    b(3);
    return c(2);
}

verified unsigned mixed(unsigned x, unsigned& y)
    ensures (result == x + 7u && y == old(y) + 2u)
{
    auto add = [x, i = 5u, &y]() mutable {
        ++y;
        ++i;
        ++x;
        return x + i;
    };
    auto other = add;
    add();
    return other();
}

verified unsigned shared(unsigned& x)
    ensures (result == old(x) + 2u && result == x)
{
    auto step = [&r = x]() {
        ++r;
        return r;
    };
    const auto other = step;
    step();
    return other();
}

verified unsigned copied_empty(unsigned x)
    ensures (result == x)
{
    auto read = [](auto value) { return value; };
    auto copy = read;
    return copy(x);
}

int main() {
    unsigned y = 4u;
    return copied_closure(8) == 8 && independent(2u) == 4u && copied_twice(3u) == 6u && mixed(4u, y) == 11u &&
                   y == 6u && shared(y) == 8u && y == 8u && copied_empty(2u) == 2u
               ? 0
               : 1;
}
