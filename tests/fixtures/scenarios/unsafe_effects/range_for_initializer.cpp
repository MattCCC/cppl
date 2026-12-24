// SPEC: UNSAFE-005
// The init-statement of a range `for` inside an unsafe block writes like any
// other statement there.

verified unsigned false_init_statement_assigns()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int a[2] = {1, 2};
        for (x = 5u; int y : a) {
            (void)y;
        }
    }
    return x;
}

verified unsigned false_init_statement_takes_the_address()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int a[2] = {1, 2};
        for (unsigned* p = &x; int y : a) {
            *p = static_cast<unsigned>(y) + 5u;
        }
    }
    return x;
}

verified unsigned false_init_statement_binds_a_reference()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int a[2] = {1, 2};
        for (unsigned& r = x; int y : a) {
            r = static_cast<unsigned>(y) + 5u;
        }
    }
    return x;
}

// The range itself and the loop variable are looked at the same way.
verified unsigned false_body_assigns()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int a[2] = {1, 2};
        for (int y : a) {
            x += static_cast<unsigned>(y);
        }
    }
    return x;
}

verified unsigned true_nothing_written()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int a[2] = {1, 2};
        for (int total = 0; int y : a) {
            total += y;
        }
    }
    return x;
}
