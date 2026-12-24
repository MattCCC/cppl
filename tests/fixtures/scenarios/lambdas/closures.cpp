// A closure is an object: it copies what it captures by value when it is made,
// names what it captures by reference, and a copy of it has a state of its own.
//
// SPEC: EXPR-029, CONSTRUCT-078, DEFINEDBEHAVIOR-009

namespace closures {

struct Meter {
    unsigned count;

    verified unsigned true_captures_this_by_reference()
        expects (count < 100u)
        ensures (result == old(count) + 1u && count == old(count) + 1u)
    {
        auto step = [this]() {
            count += 1u;
        };
        step();
        return count;
    }

    verified unsigned true_captures_a_copy_of_this()
        expects (count < 100u)
        ensures (result == old(count) + 1u && count == old(count))
    {
        auto step = [*this]() mutable {
            count += 1u;
            return count;
        };
        return step();
    }

    verified unsigned false_copy_of_this_writes_through()
        expects (count < 100u)
        ensures (count == old(count) + 1u)
    {
        auto step = [*this]() mutable {
            count += 1u;
            return count;
        };
        return step();
    }
};

verified unsigned true_value_is_taken_when_it_is_made(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned local = n;
    auto read = [local]() {
        return local;
    };
    local += 1u;
    return read();
}

verified unsigned false_value_is_taken_when_it_is_called(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned local = n;
    auto read = [local]() {
        return local;
    };
    local += 1u;
    return read();
}

verified unsigned true_reference_is_read_when_it_is_called(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned local = n;
    auto read = [&local]() {
        return local;
    };
    local += 1u;
    return read();
}

// The state of a `mutable` closure goes on from call to call.
verified unsigned true_state_goes_on()
    ensures (result == 3u)
{
    auto next = [count = 0u]() mutable {
        count += 1u;
        return count;
    };
    next();
    next();
    return next();
}

verified unsigned false_state_starts_again()
    ensures (result == 1u)
{
    auto next = [count = 0u]() mutable {
        count += 1u;
        return count;
    };
    next();
    return next();
}

// A copy starts where the original was and goes on alone.
verified unsigned true_copy_has_its_own_state()
    ensures (result == 21u)
{
    auto next = [count = 0u]() mutable {
        count += 1u;
        return count;
    };
    next();
    auto other = next;
    const unsigned second = other();
    auto fresh = next;
    return second * 10u + fresh() - 1u;
}

verified unsigned false_copy_shares_the_state()
    ensures (result == 3u)
{
    auto next = [count = 0u]() mutable {
        count += 1u;
        return count;
    };
    next();
    auto other = next;
    other();
    return next();
}

// The initializer of a capture runs once, where the closure is made.
verified unsigned true_initializer_runs_once()
    ensures (result == 1u)
{
    unsigned runs = 0u;
    auto read = [kept = ++runs]() {
        return kept;
    };
    read();
    read();
    return runs;
}

verified unsigned true_one_inside_another(unsigned n)
    expects (n < 100u)
    ensures (result == n + 3u)
{
    auto outer = [n](unsigned a) {
        auto inner = [n, a](unsigned b) {
            return n + a + b;
        };
        return inner(2u);
    };
    return outer(1u);
}

verified unsigned true_generic_parameter(unsigned n)
    expects (n < 100u)
    ensures (result == n + 256u)
{
    auto add = [](auto a, auto b) {
        return a + b;
    };
    return add(n, 0u) + add(static_cast<unsigned char>(200u), static_cast<unsigned char>(56u));
}

verified unsigned true_converts_its_result(unsigned n)
    ensures (result == n % 256u)
{
    auto low = [](unsigned v) -> unsigned char {
        return static_cast<unsigned char>(v);
    };
    return low(n);
}

verified unsigned true_default_capture(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == a + b)
{
    unsigned sum = 0u;
    auto add = [&, b]() {
        sum = a + b;
    };
    add();
    return sum;
}

} // namespace closures
