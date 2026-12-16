// Loops and `switch` statements in the bodies of called lambdas (SPEC.md B.23
// EXPR-029, F.13, X.78 CONSTRUCT-078, LOOP-005).
//
// Each call of a lambda runs its body where the call stands, so a loop of the
// body is entered anew by each call, from the state that call runs in: its
// invariants and its measure are owed of every call, and what one call leaves
// is what the next starts from. A `return` inside such a loop, or inside a
// `switch`, leaves the body and nothing around the call, where a `break` is the
// caller's own loop's. Each function is the accepted twin of a false claim in
// tests/fixtures/negative/lambda_statement_claims.cpp, refused by
// tests/negative/lambdas.sh. `main` runs every function.

// Two calls in one expression are two loops, each of its own count.
// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned looped_twice(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + y)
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

// A loop that writes through a reference capture writes the caller's variable:
// the second call starts from what the first left.
// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned written_through_capture(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + y)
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
    add(y, x);
    return total;
}

// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned written_through_parameter(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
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

// A return inside the body's loop resumes the caller after the call.
// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned returned_inside_loop(unsigned n)
    expects (n < 100u)
    ensures (result >= 1u && result <= 6u)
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

// The caller's own `break` after such a return leaves the caller's loop, and
// its `continue` goes on with it.
// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned broken_around_call(unsigned n)
    expects (n < 100u)
    ensures (result <= n)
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
        invariant (i <= n && seen <= i)
        decreases (n - i)
    {
        if (i == 1u) {
            continue;
        }
        if (!small(i)) {
            break;
        }
        ++seen;
    }
    return seen;
}

// A `switch` in a body: each case returns from the lambda, or breaks out of the
// `switch` and goes on in the body.
// SPEC: CONSTRUCT-078, EXPR-029
verified int switched(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 11)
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

// A call inside the caller's `switch` returns into it.
// SPEC: CONSTRUCT-078, EXPR-029
verified int switched_around_call(int x)
    expects (x >= 0 && x < 100)
    ensures (result >= 1 && result <= 3)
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

// Each call declares an array of its own.
// SPEC: CONSTRUCT-078, EXPR-029
verified unsigned kept_apart(unsigned i, unsigned v, unsigned w)
    expects (i < 3u)
    ensures (result == w)
{
    auto keep = [](unsigned at, unsigned value) {
        unsigned cells[3] = {0u, 0u, 0u};
        cells[at] = value;
        return cells[at];
    };
    const unsigned first = keep(i, v);
    const unsigned second = keep(i, w);
    return first == v ? second : w;
}

// A generic lambda's loop is the one of the specialization each call runs.
// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned generic_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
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
    const bool loops = looped_twice(3u, 4u) == 7u && written_through_capture(3u, 4u) == 7u &&
                       written_through_parameter(3u) == 4u && returned_inside_loop(3u) == 1u &&
                       returned_inside_loop(9u) == 6u && broken_around_call(9u) == 2u && generic_loop(3u) == 3u;
    const bool switches = switched(3) == 14 && switched_around_call(5) == 2 && switched_around_call(0) == 1 &&
                          switched_around_call(1) == 3 && kept_apart(1u, 2u, 3u) == 3u;
    return loops && switches ? 0 : 1;
}
