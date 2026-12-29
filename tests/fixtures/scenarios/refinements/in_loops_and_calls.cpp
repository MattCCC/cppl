// SPEC: REFINE-001, REFINE-003, REFINE-010, LOOP-001
// A refined value through loops, calls and the bounds of other values.

type Small = unsigned where (self < 10u);
type Even = unsigned where (self % 2u == 0u);
type Index(unsigned n) = unsigned where (self < n);

// Every write in a loop brings the evidence again.
verified unsigned true_refined_counter_stays_small(unsigned n)
    ensures (result < 10u)
{
    Small s = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (s < 9u) {
            s = s + 1u;
        }
        ++i;
    }
    return s;
}

verified unsigned false_refined_counter_grows_unchecked(unsigned n)
    ensures (result < 10u)
{
    Small s = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        s = s + 1u;
        ++i;
    }
    return s;
}

// The refinement holds at the loop's head without being written there.
verified unsigned true_refinement_is_a_loop_fact(Small start, unsigned n)
    ensures (result < 10u)
{
    Small s = start;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        s = s / 2u;
        ++i;
    }
    return s;
}

verified unsigned true_even_stays_even(unsigned n)
    expects (n <= 100u)
    ensures (result % 2u == 0u)
{
    Even e = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && e <= 2u * i)
        decreases (n - i)
    {
        e = e + 2u;
        ++i;
    }
    return e;
}

verified unsigned false_even_takes_an_odd_step(unsigned n)
    expects (n <= 100u)
    ensures (result % 2u == 0u)
{
    Even e = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && e <= 3u * i)
        decreases (n - i)
    {
        e = e + 3u;
        ++i;
    }
    return e;
}

// The bound of an index is another value of the call.
verified unsigned true_index_is_below_its_bound(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i;
}

verified unsigned false_index_is_below_a_smaller_bound(const unsigned n, const Index<n> i)
    expects (n > 1u)
    ensures (result < n - 1u)
{
    return i;
}

verified unsigned true_caller_brings_the_bound()
    ensures (result < 8u)
{
    return true_index_is_below_its_bound(8u, 5u);
}

verified unsigned false_caller_passes_the_bound_itself()
    ensures (true)
{
    return true_index_is_below_its_bound(8u, 8u);
}

verified unsigned true_tested_index(const unsigned n, const unsigned i)
    ensures (result <= n)
{
    if (i < n) {
        return true_index_is_below_its_bound(n, i);
    }
    return n;
}

verified unsigned false_untested_index(const unsigned n, const unsigned i)
    ensures (result <= n)
{
    return true_index_is_below_its_bound(n, i);
}

// An index read in a loop is below the size the loop runs to.
verified unsigned true_loop_counter_is_an_index(const unsigned n)
    ensures (result == 0u || result < n)
{
    unsigned last = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && (last == 0u || last < n))
        decreases (n - i)
    {
        last = true_index_is_below_its_bound(n, i);
        ++i;
    }
    return last;
}

verified unsigned false_loop_runs_one_past_the_bound(const unsigned n)
    expects (n < 1000u)
    ensures (true)
{
    unsigned last = 0u;
    unsigned i = 0u;
    while (i <= n)
        invariant (i <= n + 1u)
        decreases (n + 1u - i)
    {
        last = true_index_is_below_its_bound(n, i);
        ++i;
    }
    return last;
}

// A result that is refined is known to the caller as that.
verified Small clipped(unsigned x)
    ensures (result <= x)
{
    if (x < 10u) {
        return x;
    }
    return 9u;
}

verified unsigned true_refined_result_at_the_caller(unsigned x)
    ensures (result < 20u)
{
    return clipped(x) + clipped(x / 2u);
}

verified unsigned false_refined_result_says_more(unsigned x)
    ensures (result < 18u)
{
    return clipped(x) + clipped(x / 2u);
}
