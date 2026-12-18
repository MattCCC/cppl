// References, objects and packs captured by lambdas (SPEC.md B.23 EXPR-029,
// F.13, X.78 CONSTRUCT-078).
//
// An init-capture `&r = e` is a name of the storage `e` names where the closure
// is created, so what a call writes through it the caller reads. `*this`
// captured is a copy of the object as it is there, which the body's `this` and
// its members mean, whatever is written to the object since. A pack captured is
// one capture for each of its elements. Each function is the accepted twin of a
// false claim in tests/fixtures/negative/lambda_capture_claims.cpp, refused by
// tests/negative/lambdas.sh. `main` runs every function.

struct Pair {
    int a;
    int b;
};

// ---- references -----------------------------------------------------------------

// SPEC: CONSTRUCT-078, EXPR-029, 12.9
verified int bound_by_name(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    int value = x;
    auto bump = [&r = value]() {
        r = r + 1;
    };
    bump();
    bump();
    return value;
}

// A parameter nothing here writes.
// SPEC: CONSTRUCT-078, EXPR-029
verified int bound_to_parameter(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto next = [&r = x]() {
        return r + 1;
    };
    return next();
}

// SPEC: CONSTRUCT-078, EXPR-029, 12.9
verified int bound_members(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    Pair pair{x, 1};
    auto move = [&from = pair.a, &to = pair.b]() {
        to = to + from;
        from = 0;
    };
    move();
    return pair.a + pair.b;
}

// SPEC: CONSTRUCT-078, EXPR-029, 12.9
verified int bound_object(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 7)
{
    Pair pair{3, 7};
    auto set = [&whole = pair](int v) {
        whole.a = v;
        return whole.b;
    };
    const int kept = set(x);
    return kept + pair.a;
}

// A copy of a variable beside a reference to it: the copy keeps its value.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copied_and_bound(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 9)
{
    int value = x;
    auto replace = [value, &now = value](int v) {
        now = v;
        return value;
    };
    const int before = replace(9);
    return before + value;
}

// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned bound_before_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned total = 0u;
    auto step = [&sum = total]() {
        sum = sum + 1u;
    };
    unsigned i = 0u;
    while (i < n)
        invariant (total == i && i <= n)
        decreases (n - i)
    {
        step();
        ++i;
    }
    return total;
}

// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified unsigned bound_in_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned total = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (total == i && i <= n)
        decreases (n - i)
    {
        auto step = [&sum = total]() {
            sum = sum + 1u;
        };
        step();
        ++i;
    }
    return total;
}

// ---- the implicit object ----------------------------------------------------------

struct Meter {
    int total;
    int step;

    verified int sum() const
        expects (total >= 0 && total < 100 && step >= 0 && step < 100)
        ensures (result == total + step)
    {
        return total + step;
    }

    // SPEC: CONSTRUCT-078, EXPR-029, CONTRACT-009
    verified int copied_then_written()
        expects (total >= 0 && total < 100)
        ensures (result == old(total) + 7 && total == 7)
    {
        auto held = [*this]() {
            return total;
        };
        total = 7;
        const int before = held();
        return before + this->total;
    }

    // The copy, and a reference to a member of the object itself.
    // SPEC: CONSTRUCT-078, EXPR-029, CONTRACT-009
    verified int replaced(int v)
        expects (v >= 0 && v < 100)
        ensures (result == old(total) && total == v)
    {
        auto replace = [*this, &now = total](int given) {
            now = given;
            return total;
        };
        return replace(v);
    }

    // A member function called in the body is called on the copy.
    // SPEC: CONSTRUCT-078, EXPR-029, CLASS-008
    verified int called_on_copy(int v)
        expects (total >= 0 && total < 100 && step >= 0 && step < 100 && v >= 0 &&
                                               v < 100)
        ensures (result == old(total) + old(step) && total == v)
    {
        auto held = [*this]() {
            return sum();
        };
        total = v;
        return held();
    }
};

// ---- packs ------------------------------------------------------------------------

// SPEC: CONSTRUCT-078, EXPR-029
template <typename... Values>
verified int copied_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (0 + ... + values))
{
    auto total = [values...]() {
        return (0 + ... + values);
    };
    return total();
}

// SPEC: CONSTRUCT-078, EXPR-029
template <typename... Values>
verified int referenced_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (1 + ... + values))
{
    auto total = [&values..., one = 1]() {
        return (one + ... + values);
    };
    return total();
}

#if __cplusplus >= 202002L
// SPEC: CONSTRUCT-078, EXPR-029
template <typename... Values>
verified int initialized_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (0 + ... + values))
{
    auto total = [... held = values]() {
        return (0 + ... + held);
    };
    return total();
}

// SPEC: CONSTRUCT-078, EXPR-029
template <typename... Values>
verified int bound_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (0 + ... + values))
{
    auto total = [&... held = values]() {
        return (0 + ... + held);
    };
    return total();
}
#endif

int main() {
    Meter written{3, 4};
    const int before = written.copied_then_written();
    Meter swapped{3, 4};
    const int old_total = swapped.replaced(8);
    Meter called{3, 4};
    const int old_sum = called.called_on_copy(9);
    const bool references = bound_by_name(3) == 5 && bound_to_parameter(3) == 4 && bound_members(3) == 4 &&
                            bound_object(3) == 10 && copied_and_bound(3) == 12 && bound_before_loop(3u) == 3u &&
                            bound_in_loop(3u) == 3u;
    const bool objects = before == 10 && written.total == 7 && old_total == 3 && swapped.total == 8 && old_sum == 7 &&
                         called.total == 9 && called.sum() == 13;
    bool packs = copied_pack(1, 2) == 3 && referenced_pack(1, 2) == 4;
#if __cplusplus >= 202002L
    packs = packs && initialized_pack(1, 2) == 3 && bound_pack(1, 2) == 3;
#endif
    return references && objects && packs ? 0 : 1;
}
