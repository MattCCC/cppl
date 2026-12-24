// A bit-field holds the values of its width. What becomes of any other is left
// to the implementation ([expr.ass]/6), so writing one is refused, and the
// neighbours of a field stay as they are. Read in an expression a field is an
// `int` where `int` holds all its values ([conv.prom]/5).
//
// SPEC: ARITH-013, EXPR-019, CONSTRUCT-122

namespace bit_fields {

struct Packed {
    unsigned low : 3;
    unsigned high : 5;
    int balance : 4;
    bool set : 1;
};

verified unsigned true_holds_what_fits(Packed& p, unsigned v)
    expects (v < 8u)
    ensures (result == v)
{
    p.low = v;
    return p.low;
}

verified unsigned false_holds_what_does_not_fit(Packed& p, unsigned v)
    expects (v < 16u)
    ensures (result == v)
{
    p.low = v;
    return p.low;
}

verified unsigned false_reduces_to_its_width(Packed& p)
    ensures (result == 1u)
{
    p.low = 9u;
    return p.low;
}

// The value of the assignment is read back from the field.
verified unsigned true_assignment_yields_what_is_stored(Packed& p)
    ensures (result == 7u)
{
    return p.low = 7u;
}

verified unsigned false_assignment_yields_what_was_written(Packed& p)
    ensures (result == 9u)
{
    return p.low = 9u;
}

verified void true_neighbour_stays(Packed& p, unsigned v)
    expects (v < 8u)
    ensures (p.high == old(p.high) && p.balance == old(p.balance))
{
    p.low = v;
}

verified void true_steps_to_its_greatest_value(Packed& p)
    ensures (p.low == 7u && p.high == old(p.high))
{
    p.low = 6u;
    ++p.low;
}

verified void false_steps_past_its_greatest_value(Packed& p)
    ensures (p.low == 0u && p.high == old(p.high))
{
    p.low = 7u;
    ++p.low;
}

verified void false_carries_into_its_neighbour(Packed& p)
    expects (p.high < 31u)
    ensures (p.high == old(p.high) + 1u)
{
    p.low = 7u;
    ++p.low;
}

// Three unsigned bits are promoted to `int`, so the difference is negative.
verified int true_promotes_to_int(Packed& p)
    ensures (result == -1)
{
    p.low = 7u;
    return p.low - 8;
}

verified int false_stays_unsigned(Packed& p)
    ensures (result > 0)
{
    p.low = 7u;
    return p.low - 8;
}

verified int true_signed_limits(Packed& p)
    ensures (result == -8)
{
    p.balance = -8;
    return p.balance;
}

verified int false_past_the_signed_limit(Packed& p)
    ensures (result == 8)
{
    p.balance = 8;
    return p.balance;
}

verified bool true_any_other_value_is_true(Packed& p, unsigned v)
    expects (v != 0u)
    ensures (result)
{
    p.set = v;
    return p.set;
}

// Two fields of one object, written in one expression each.
verified unsigned true_sum_of_two_fields(Packed& p)
    ensures (result == 36u)
{
    p.low = 5u;
    p.high = 31u;
    return static_cast<unsigned>(p.low + p.high);
}

verified unsigned false_sum_wraps_in_the_field(Packed& p)
    ensures (result == 4u)
{
    p.low = 5u;
    p.high = 31u;
    return static_cast<unsigned>(p.low + p.high);
}

} // namespace bit_fields
