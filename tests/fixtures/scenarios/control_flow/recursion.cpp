// SPEC: TERMINATION-004, TERMINATION-007
// A recursive call is known by the contract alone, and its measure is owed to
// go down.

verified unsigned true_down_to_zero(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_down_to_zero(n - 1u);
}

verified unsigned false_same_argument(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return false_same_argument(n);
}

verified unsigned false_proves_itself(unsigned n)
    ensures (result == 5u)
    decreases (n)
{
    return false_proves_itself(n);
}

verified unsigned false_wraps_below_zero(unsigned n)
    ensures (true)
    decreases (n)
{
    return false_wraps_below_zero(n - 1u);
}

verified unsigned true_two_measures(unsigned a, unsigned b)
    ensures (result == 0u)
    decreases (a, b)
{
    if (a == 0u) {
        return 0u;
    }
    if (b == 0u) {
        return true_two_measures(a - 1u, 7u);
    }
    return true_two_measures(a, b - 1u);
}

verified unsigned false_two_measures_the_wrong_way(unsigned a, unsigned b)
    ensures (result == 0u)
    decreases (b, a)
{
    if (a == 0u) {
        return 0u;
    }
    if (b == 0u) {
        return false_two_measures_the_wrong_way(a - 1u, 7u);
    }
    return false_two_measures_the_wrong_way(a, b - 1u);
}

verified unsigned true_sum_to(unsigned n)
    expects (n < 1000u)
    ensures (result >= n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    const unsigned rest = true_sum_to(n - 1u);
    if (rest > 1000000u) {
        return n;
    }
    return rest + n;
}

verified unsigned false_half_of_zero(unsigned n)
    ensures (true)
    decreases (n)
{
    return false_half_of_zero(n / 2u);
}

verified unsigned true_half(unsigned n)
    ensures (true)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_half(n / 2u);
}
