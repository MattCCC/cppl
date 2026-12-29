// SPEC: STORAGE-012
// A contract that says two references name two objects, or one, is owed that
// by every caller, and says nothing of a pair it does not name.

verified void set_both(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (a == 1u && b == 2u)
{
    a = 1u;
    b = 2u;
}

verified unsigned true_two_locals_are_apart()
    ensures (result == 3u)
{
    unsigned x = 0u;
    unsigned y = 0u;
    set_both(x, y);
    return x + y;
}

verified unsigned false_one_local_twice()
    ensures (true)
{
    unsigned x = 0u;
    set_both(x, x);
    return x;
}

verified void false_parameters_may_be_one(unsigned& p, unsigned& q)
    ensures (true)
{
    set_both(p, q);
}

verified void true_parameters_stated_apart(unsigned& p, unsigned& q)
    expects (&p != &q)
    ensures (p == 1u && q == 2u)
{
    set_both(p, q);
}

verified void true_arguments_the_other_way(unsigned& p, unsigned& q)
    expects (&p != &q)
    ensures (p == 2u && q == 1u)
{
    set_both(q, p);
}

verified void false_arguments_the_other_way_keep_their_places(unsigned& p, unsigned& q)
    expects (&p != &q)
    ensures (p == 1u && q == 2u)
{
    set_both(q, p);
}

verified unsigned false_local_and_a_reference_to_it()
    ensures (true)
{
    unsigned x = 0u;
    unsigned& r = x;
    set_both(x, r);
    return x;
}

verified unsigned true_local_and_a_parameter(unsigned& p)
    ensures (result == 1u && p == 2u)
{
    unsigned x = 0u;
    set_both(x, p);
    return x;
}

verified void false_pairs_do_not_chain(unsigned& a, unsigned& b, unsigned& c)
    expects (&a != &b && &b != &c)
    ensures (a == 1u && b == 2u)
{
    a = 1u;
    b = 2u;
    c = 3u;
}

verified void true_every_pair_is_named(unsigned& a, unsigned& b, unsigned& c)
    expects (&a != &b && &b != &c && &a != &c)
    ensures (a == 1u && b == 2u && c == 3u)
{
    a = 1u;
    b = 2u;
    c = 3u;
}

verified unsigned false_three_given_two()
    ensures (true)
{
    unsigned x = 0u;
    unsigned y = 0u;
    true_every_pair_is_named(x, y, x);
    return x;
}

verified unsigned true_three_given_three()
    ensures (result == 6u)
{
    unsigned x = 0u;
    unsigned y = 0u;
    unsigned z = 0u;
    true_every_pair_is_named(x, y, z);
    return x + y + z;
}

verified void add_into(unsigned& total, const unsigned& part)
    expects (total < 1000u && part < 1000u)
    ensures (total == old(total) + old(part))
{
    total += part;
}

verified unsigned true_added_to_itself()
    ensures (result == 6u)
{
    unsigned x = 3u;
    add_into(x, x);
    return x;
}

verified void false_part_read_only_here_is_kept(unsigned& total, const unsigned& part)
    expects (total < 1000u && part < 1000u)
    ensures (part == old(part))
{
    total += part;
}

verified void true_part_apart_is_kept(unsigned& total, const unsigned& part)
    expects (&total != &part)
    expects (total < 1000u && part < 1000u)
    ensures (part == old(part) && total == old(total) + part)
{
    total += part;
}

verified unsigned true_apart_survives_a_call(unsigned& p, unsigned& q)
    expects (&p != &q)
    ensures (p == 1u && q == 2u)
{
    set_both(p, q);
    set_both(p, q);
    return p;
}
