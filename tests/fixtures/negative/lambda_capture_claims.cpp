// The refused twins of `../lambda_captures.cpp`: for each function, one claim past
// what C++ computes where a lambda binds a reference, copies `*this` or captures a
// pack.

struct Pair {
    int a;
    int b;
};

// ---- references -----------------------------------------------------------------

verified int bound_by_name(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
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
verified int bound_to_parameter(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto next = [&r = x]() {
        return r + 1;
    };
    return next();
}

verified int bound_members(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    Pair pair{x, 1};
    auto move = [&from = pair.a, &to = pair.b]() {
        to = to + from;
        from = 0;
    };
    move();
    return pair.a + pair.b;
}

verified int bound_object(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 10)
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
verified int copied_and_bound(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 18)
{
    int value = x;
    auto replace = [value, &now = value](int v) {
        now = v;
        return value;
    };
    const int before = replace(9);
    return before + value;
}

verified unsigned bound_before_loop(unsigned n)
    expects (n < 100u)
    ensures (result == 0u)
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

verified unsigned bound_in_loop(unsigned n)
    expects (n < 100u)
    ensures (result == 0u)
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

    verified int copied_then_written()
        expects (total >= 0 && total < 100)
        ensures (result == 14 && total == 7)
    {
        auto held = [*this]() {
            return total;
        };
        total = 7;
        const int before = held();
        return before + this->total;
    }

    // The copy, and a reference to a member of the object itself.
    verified int replaced(int v)
        expects (v >= 0 && v < 100)
        ensures (result == v && total == v)
    {
        auto replace = [*this, &now = total](int given) {
            now = given;
            return total;
        };
        return replace(v);
    }

    // A member function called in the body is called on the copy.
    verified int called_on_copy(int v)
        expects (total >= 0 && total < 100 && step >= 0 && step < 100 && v >= 0 && v < 100)
        ensures (result == v + old(step) && total == v)
    {
        auto held = [*this]() {
            return sum();
        };
        total = v;
        return held();
    }
};

// ---- packs ------------------------------------------------------------------------

template <typename... Values>
verified int copied_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (1 + ... + values))
{
    auto total = [values...]() {
        return (0 + ... + values);
    };
    return total();
}

template <typename... Values>
verified int referenced_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (0 + ... + values))
{
    auto total = [&values..., one = 1]() {
        return (one + ... + values);
    };
    return total();
}

template <typename... Values>
verified int initialized_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (1 + ... + values))
{
    auto total = [... held = values]() {
        return (0 + ... + held);
    };
    return total();
}

template <typename... Values>
verified int bound_pack(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (1 + ... + values))
{
    auto total = [&... held = values]() {
        return (0 + ... + held);
    };
    return total();
}

int main() {
    return copied_pack(1, 2) + referenced_pack(1, 2) + initialized_pack(1, 2) + bound_pack(1, 2);
}
