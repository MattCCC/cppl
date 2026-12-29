// SPEC: CONTRACT-001, WORD-008, WORD-015, VERIFIED-001
// The clauses follow the whole ordinary declarator, however it is written.

verified auto true_trailing_return_type(unsigned x) -> unsigned
    ensures (result == x + 1u)
{
    return x + 1u;
}

verified auto false_trailing_return_type(unsigned x) -> unsigned
    ensures (result == x)
{
    return x + 1u;
}

verified auto true_trailing_type_after_noexcept(unsigned x) noexcept -> unsigned
    ensures (result == x)
{
    return x;
}

verified unsigned true_noexcept_with_an_operand(unsigned x) noexcept(true)
    ensures (result == x * 2u)
{
    return x + x;
}

verified unsigned false_noexcept_with_an_operand(unsigned x) noexcept(true)
    ensures (result == x * 2u)
{
    return x + x + 1u;
}

// The type of `result` is the one the trailing type names.
verified auto true_trailing_decltype(unsigned x) -> decltype(x)
    ensures (result == x)
{
    return x;
}

verified auto true_trailing_type_narrows(unsigned x) -> unsigned char
    expects (x <= 255u)
    ensures (result == x)
{
    return static_cast<unsigned char>(x);
}

verified auto false_trailing_type_narrows(unsigned x) -> unsigned char
    ensures (result == x)
{
    return static_cast<unsigned char>(x % 256u);
}

// A deduced result takes its type from the body.
verified auto true_deduced_result(unsigned x)
    ensures (result == x + 2u)
{
    return x + 2u;
}

verified auto false_deduced_result(unsigned x)
    ensures (result == x + 3u)
{
    return x + 2u;
}

[[nodiscard]] verified unsigned true_attribute_before_the_modifier(unsigned x)
    ensures (result == x)
{
    return x;
}

verified static inline unsigned true_specifiers_before_the_type(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned inline static false_specifiers_after_the_type(unsigned x)
    ensures (result == x + 1u)
{
    return x;
}

verified constexpr unsigned true_constexpr_function(unsigned x)
    ensures (result == x + 1u)
{
    return x + 1u;
}

verified unsigned true_default_argument(unsigned x, unsigned step = 3u)
    ensures (result == x + step)
{
    return x + step;
}

verified unsigned true_call_takes_the_default_argument()
    ensures (result == 10u)
{
    return true_default_argument(7u);
}

verified unsigned false_call_takes_the_default_argument()
    ensures (result == 8u)
{
    return true_default_argument(7u);
}

struct Counter {
    unsigned count;

    verified unsigned true_const_member() const
        ensures (result == count)
    {
        return count;
    }

    verified auto true_const_member_with_a_trailing_type() const noexcept -> unsigned
        ensures (result == count + 1u)
    {
        return count + 1u;
    }

    verified auto false_const_member_with_a_trailing_type() const noexcept -> unsigned
        ensures (result == count)
    {
        return count + 1u;
    }

    verified void true_member_that_writes(unsigned by) &
        ensures (count == old(count) + by)
    {
        count = count + by;
    }

    verified void false_member_that_writes(unsigned by) &
        ensures (count == old(count))
    {
        count = count + by;
    }
};

verified unsigned true_members_called_in_turn()
    ensures (result == 6u)
{
    Counter c{2u};
    c.true_member_that_writes(3u);
    return c.true_const_member_with_a_trailing_type();
}

verified unsigned false_members_called_in_turn()
    ensures (result == 5u)
{
    Counter c{2u};
    c.true_member_that_writes(3u);
    return c.true_const_member_with_a_trailing_type();
}
