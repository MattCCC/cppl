// SPEC: REFINE-001, REFINE-003, REFINE-010, INTERACT-010
// A value enters a refinement with evidence only, and every write through any
// name has to bring it again.

type Small = unsigned where (self < 10u);
type Even = unsigned where (self % 2u == 0u);
type SmallEven = Small where (self % 2u == 0u);
type Index(unsigned n) = unsigned where (self < n);

verified Small false_any_value(unsigned x)
    ensures (true)
{
    return x;
}

verified Small true_tested_value(unsigned x)
    ensures (true)
{
    if (x < 10u) {
        return x;
    }
    return 0u;
}

verified unsigned true_refinement_is_known(Small x)
    ensures (result < 10u)
{
    return x;
}

verified unsigned false_refinement_says_more(Small x)
    ensures (result < 9u)
{
    return x;
}

verified Small true_stronger_to_weaker(SmallEven x)
    ensures (result == x)
{
    return x;
}

verified SmallEven false_weaker_to_stronger(Small x)
    ensures (true)
{
    return x;
}

verified Even true_other_base(SmallEven x)
    ensures (result == x)
{
    return x;
}

verified Small false_incremented(Small x)
    ensures (true)
{
    return x + 1u;
}

verified unsigned false_write_through_a_plain_reference()
    ensures (result < 10u)
{
    Small x = 4u;
    unsigned& r = x;
    r = 40u;
    return x;
}

verified unsigned false_out_of_range_for_a_moment()
    ensures (result == 5u)
{
    Small x = 9u;
    x = x + 6u;
    x = 5u;
    return x;
}

verified unsigned true_index(Index<4u> i)
    ensures (result < 4u)
{
    const unsigned a[4] = {0u, 1u, 2u, 3u};
    return a[i];
}

verified unsigned false_index_of_a_longer_array(Index<5u> i)
    ensures (true)
{
    const unsigned a[4] = {0u, 1u, 2u, 3u};
    return a[i];
}

verified Index<8u> true_smaller_index_is_a_larger_one(Index<4u> i)
    ensures (result == i)
{
    return i;
}

verified Index<4u> false_larger_index_is_a_smaller_one(Index<8u> i)
    ensures (true)
{
    return i;
}

verified Index<0u> false_index_of_nothing()
    ensures (true)
{
    return 0u;
}

verified unsigned true_nobody_can_call_this(Index<0u> i)
    ensures (result == 77u)
{
    return i;
}
