// SPEC: UNSAFE-005
// STANDARDS: c++20 c++23 c++26
// Every way out of an unsafe block is one the caller may see, and what the block
// may change is not known behind it.

verified unsigned false_return_in_a_statement_expression()
    ensures (result == 1u)
{
    unsafe {
        const int a[2] = {1, 2};
        for (int start = ({
                 if (a[0] == 1) {
                     return 5u;
                 }
                 0;
             });
             int y : a) {
            (void)y;
            (void)start;
        }
    }
    return 1u;
}

verified unsigned false_changed_by_a_nested_lambda()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        auto change = [&x] {
            x = 7u;
        };
        change();
    }
    return x;
}

verified unsigned false_changed_through_a_structured_binding()
    ensures (result == 1u)
{
    struct Pair {
        unsigned first;
        unsigned second;
    };
    Pair pair{1u, 2u};
    unsafe {
        auto& [first, second] = pair;
        first = second;
    }
    return pair.first;
}

verified unsigned false_changed_by_a_switch_initializer()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        switch (x = 9u; x) {
            default:
                break;
        }
    }
    return x;
}

verified unsigned false_changed_by_an_if_initializer()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        if (x = 9u; x > 3u) {
        }
    }
    return x;
}

verified unsigned false_changed_in_a_condition()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        while (x++ < 3u) {
        }
    }
    return x;
}

verified unsigned false_changed_by_a_default_argument()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        struct Local {
            static unsigned set(unsigned& place, unsigned value = 6u) {
                return place = value;
            }
        };
        Local::set(x);
    }
    return x;
}

verified unsigned true_reads_only()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        volatile unsigned copy = x;
        (void)copy;
    }
    return x;
}

verified unsigned false_reference_initializer()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        unsigned& alias = x;
        alias = 4u;
    }
    return x;
}

verified unsigned false_copy_then_write()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        unsigned copy = x;
        x = copy + 1u;
    }
    return x;
}

verified unsigned false_write_in_initializer()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        unsigned copy = ++x;
        (void)copy;
    }
    return x;
}

verified unsigned true_changes_its_own_local()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        unsigned y = x;
        y = 4u;
        (void)y;
    }
    return x;
}
