// A reference or pointer that outlives its object names nothing. A temporary
// bound to a reference lives as long as the reference; one bound inside a
// longer expression does not ([class.temporary]/6).
//
// SPEC: STORAGE-003, CONSTRUCT-017, DEFINEDBEHAVIOR-009, DEFINEDBEHAVIOR-014

namespace lifetimes {

struct Pair {
    unsigned first;
    unsigned second;
};

verified Pair pair_of(unsigned a, unsigned b)
    ensures (result.first == a && result.second == b)
{
    return Pair{a, b};
}

verified unsigned true_temporary_lives_with_its_reference(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    const unsigned& kept = n + 1u;
    return kept;
}

verified unsigned true_member_of_a_temporary_in_one_expression(unsigned n)
    ensures (result == n)
{
    return pair_of(n, 0u).first;
}

// The whole object lives as long as the reference to it.
verified unsigned true_object_lives_with_its_reference(unsigned n)
    ensures (result == n)
{
    const Pair& kept = pair_of(n, 0u);
    return kept.first;
}

verified const unsigned& false_returns_a_local(unsigned n)
    ensures (result == n)
{
    const unsigned local = n;
    return local;
}

verified const unsigned& false_returns_a_value_parameter(unsigned n)
    ensures (result == n)
{
    return n;
}

verified const unsigned& true_returns_what_it_was_given(const unsigned& n)
    ensures (result == n)
{
    return n;
}

// The block that declared the object is over when the pointer is read.
verified unsigned false_reads_behind_the_block(unsigned n)
    ensures (result == n)
{
    const unsigned* kept = nullptr;
    {
        const unsigned local = n;
        kept = &local;
    }
    return *kept;
}

verified unsigned true_reads_inside_the_block(unsigned n)
    ensures (result == n)
{
    unsigned copy = 0u;
    {
        const unsigned local = n;
        const unsigned* kept = &local;
        copy = *kept;
    }
    return copy;
}

// A loop's own variable is a new object each turn.
verified unsigned false_keeps_the_variable_of_a_turn(unsigned n)
    expects (n == 2u)
    ensures (result == 1u)
{
    const unsigned* kept = nullptr;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n)
    {
        const unsigned local = i;
        kept = &local;
    }
    return *kept;
}

// A reference names its object, not the value it had.
verified unsigned true_reference_follows_its_object(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned local = n;
    const unsigned& named = local;
    local += 1u;
    return named;
}

verified unsigned false_reference_keeps_the_value(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned local = n;
    const unsigned& named = local;
    local += 1u;
    return named;
}

// Converted on the way: the reference is bound to a temporary of its own type,
// so the object may change without it.
verified long long true_converted_reference_is_a_copy(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned local = n;
    const long long& named = local;
    local += 1u;
    return named;
}

verified long long false_converted_reference_follows(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned local = n;
    const long long& named = local;
    local += 1u;
    return named;
}

} // namespace lifetimes
