// Two steps on one object with nothing between them are undefined, and so was
// `a[i++] = i` before C++17: no result can be claimed ([intro.execution]/10).
//
// SPEC: EXPR-002, DEFINEDBEHAVIOR-001
// STANDARDS: c++20 c++23
// FLAGS: -Wno-unsequenced

namespace unsequenced {

verified unsigned false_two_steps_in_a_sum(unsigned n)
    expects (n == 1u)
    ensures (result == 3u)
{
    return n++ + n++;
}

verified unsigned false_step_beside_a_read(unsigned n)
    expects (n == 1u)
    ensures (result == 2u)
{
    return n + n++;
}

verified unsigned add(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == a + b)
{
    return a + b;
}

// Two arguments: one runs before the other, but which is not said.
verified unsigned false_first_argument_first(unsigned n)
    expects (n == 1u)
    ensures (result == 23u)
{
    unsigned scaled = 0u;
    return add((scaled = ++n) * 10u, ++n);
}

verified unsigned true_no_shared_object(unsigned a, unsigned b)
    expects (a < 50u && b < 50u)
    ensures (result == a + b + 2u)
{
    return add(++a, ++b);
}

} // namespace unsequenced
