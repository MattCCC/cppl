// The refused twins of `../lambda_statements.cpp`: a claim past what C++
// computes where a lambda whose body holds a loop or a `switch` is called.

// The second call's loop counts `y`, not `x` again.
verified unsigned looped_twice(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + x)
{
    auto count = [](unsigned n) {
        unsigned total = 0u;
        for (unsigned i = 0u; i < n; ++i)
            invariant (i <= n && total == i)
            decreases (n - i)
        {
            total = total + 1u;
        }
        return total;
    };
    return count(x) + count(y);
}

// The second call does not start from zero: its invariant does not hold where
// its loop is entered.
verified unsigned written_through_capture(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == y)
{
    unsigned total = 0u;
    auto add = [&total](unsigned n, unsigned start) {
        for (unsigned i = 0u; i < n; ++i)
            invariant (i <= n && total == start + i)
            decreases (n - i)
        {
            total = total + 1u;
        }
    };
    add(x, 0u);
    add(y, 0u);
    return total;
}

// The caller sees what the loop left in the variable the parameter binds.
verified unsigned written_through_parameter(unsigned x)
    expects (x < 100u)
    ensures (result == 8u)
{
    auto fill = [](unsigned& into, unsigned n) {
        into = 0u;
        while (into < n)
            invariant (into <= n)
            decreases (n - into)
        {
            ++into;
        }
    };
    unsigned total = 7u;
    fill(total, x);
    return total + 1u;
}

// The loop may return before it ends.
verified unsigned returned_inside_loop(unsigned n)
    expects (n < 100u)
    ensures (result == 1u)
{
    auto capped = [](unsigned limit) {
        for (unsigned i = 0u; i < limit; ++i)
            invariant (i <= limit)
            decreases (limit - i)
        {
            if (i == 5u) {
                return i;
            }
        }
        return 0u;
    };
    const unsigned found = capped(n);
    return found + 1u;
}

// The caller's `break` leaves the caller's loop before it ends.
verified unsigned broken_around_call(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    auto small = [](unsigned limit) {
        for (unsigned i = 0u; i < limit; ++i)
            invariant (i <= limit)
            decreases (limit - i)
        {
            if (i == 2u) {
                return false;
            }
        }
        return true;
    };
    unsigned seen = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && seen == i)
        decreases (n - i)
    {
        if (!small(i)) {
            break;
        }
        ++seen;
    }
    return seen;
}

// `case 1` falls through to `case 2`.
verified int switched(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 9)
{
    auto pick = [](int kind) {
        int base = 0;
        switch (kind) {
            case 0:
                return 1;
            case 1:
                base = 8;
                [[fallthrough]];
            case 2:
                base = base + 2;
                break;
            default:
                return 0;
        }
        return base;
    };
    return x + pick(0) + pick(1) + pick(7);
}

// The caller's `case 0` is not skipped by the lambda's own.
verified int switched_around_call(int x)
    expects (x >= 0 && x < 100)
    ensures (result >= 2 && result <= 3)
{
    auto sign = [](int v) {
        switch (v) {
            case 0:
                return 1;
            default:
                return 2;
        }
    };
    int found = 3;
    switch (x) {
        case 5:
            found = sign(x);
            break;
        case 0:
            found = sign(x);
            break;
        default:
            break;
    }
    return found;
}

// The second call's array does not hold what the first call wrote to its own.
verified unsigned kept_apart(unsigned i, unsigned v)
    expects (i < 3u && v > 0u)
    ensures (result == v)
{
    auto keep = [](unsigned at, unsigned value, bool store) {
        unsigned cells[3] = {0u, 0u, 0u};
        if (store) {
            cells[at] = value;
        }
        return cells[at];
    };
    const unsigned first = keep(i, v, true);
    const unsigned second = keep(i, v, false);
    return first == v ? second : v;
}

// The specialization's loop stops at the limit.
verified unsigned generic_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    auto climb = [](auto limit) {
        auto at = limit;
        at = 0u;
        while (at < limit)
            invariant (at <= limit)
            decreases (limit - at)
        {
            ++at;
        }
        return at;
    };
    return climb(n);
}

int main() {
    return 0;
}
