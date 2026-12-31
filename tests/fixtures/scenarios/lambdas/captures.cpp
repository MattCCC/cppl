// SPEC: EXPR-029, CONSTRUCT-078
// What a closure captured, and when.

verified unsigned true_copy_is_taken_when_made()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const auto f = [x] {
        return x;
    };
    x = 5u;
    return f();
}

verified unsigned false_copy_follows_the_variable()
    ensures (result == 5u)
{
    unsigned x = 1u;
    const auto f = [x] {
        return x;
    };
    x = 5u;
    return f();
}

verified unsigned true_reference_follows_the_variable()
    ensures (result == 5u)
{
    unsigned x = 1u;
    const auto f = [&x] {
        return x;
    };
    x = 5u;
    return f();
}

verified unsigned true_mutable_copy_keeps_its_state()
    ensures (result == 3u)
{
    unsigned x = 1u;
    auto f = [x]() mutable {
        return ++x;
    };
    f();
    return f();
}

verified unsigned true_mutable_copy_leaves_the_variable()
    ensures (result == 1u)
{
    unsigned x = 1u;
    auto f = [x]() mutable {
        return ++x;
    };
    f();
    return x;
}

verified unsigned true_copied_closure_has_its_own_state()
    ensures (result == 2u)
{
    unsigned x = 1u;
    auto f = [x]() mutable {
        return ++x;
    };
    auto g = f;
    f();
    f();
    return g();
}

verified unsigned true_write_through_a_reference()
    ensures (result == 7u)
{
    unsigned x = 1u;
    [&x] {
        x = 7u;
    }();
    return x;
}

verified unsigned true_initialized_capture()
    ensures (result == 3u)
{
    const unsigned x = 1u;
    return [y = x + 2u] {
        return y;
    }();
}

verified unsigned true_generic()
    ensures (result == 9u)
{
    const auto add = [](auto a, auto b) {
        return a + b;
    };
    return add(4u, 5u);
}

verified unsigned true_captures_everything_by_copy()
    ensures (result == 3u)
{
    unsigned a = 1u;
    unsigned b = 2u;
    const auto f = [=] {
        return a + b;
    };
    a = 10u;
    b = 10u;
    return f();
}

verified unsigned true_nested_closures()
    ensures (result == 2u)
{
    unsigned x = 0u;
    const auto outer = [&x] {
        const auto inner = [&x] {
            ++x;
        };
        inner();
        inner();
    };
    outer();
    return x;
}

struct Object {
    unsigned value = 4u;

    verified unsigned true_captures_the_object()
        ensures (result == old(value) + 1u)
    {
        const auto f = [this] {
            ++value;
        };
        f();
        return value;
    }

    verified unsigned true_captures_a_copy_of_the_object()
        ensures (result == old(value))
    {
        const auto f = [*this] {
            return value;
        };
        ++value;
        return f();
    }
};

verified unsigned read_through(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

// A write through a pointer may reach a local whose address was handed out,
// and never the copy a closure took of it.
verified unsigned true_copy_of_a_reached_local_keeps_its_value(unsigned* p)
    expects (writable(p))
    ensures (result == 1u)
{
    const unsigned x = 1u;
    const unsigned seen = read_through(&x);
    const auto f = [x] {
        return x;
    };
    *p = seen;
    return f();
}
