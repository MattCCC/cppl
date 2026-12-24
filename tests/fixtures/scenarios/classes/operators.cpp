// An operator of a class is a function of that name: what it does is what its
// body does, whatever its sign suggests, and overloaded `&&` and `,` evaluate
// both operands.
//
// SPEC: EXPR-022, CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063

namespace operators {

struct Money {
    unsigned cents;

    verified Money operator+(const Money& other) const
        expects (cents < 1000u && other.cents < 1000u)
        ensures (result.cents == cents + other.cents)
    {
        return Money{cents + other.cents};
    }

    verified bool operator==(const Money& other) const
        ensures (result == (cents == other.cents))
    {
        return cents == other.cents;
    }

    // The sign says less than, the body greater than.
    verified bool operator<(const Money& other) const
        ensures (result == (cents > other.cents))
    {
        return cents > other.cents;
    }

    verified unsigned operator[](unsigned scale) const
        expects (cents < 1000u && scale < 1000u)
        ensures (result == cents * scale)
    {
        return cents * scale;
    }

    verified explicit operator bool() const
        ensures (result == (cents != 0u))
    {
        return cents != 0u;
    }

    verified unsigned operator()(unsigned more) const
        expects (cents < 1000u && more < 1000u)
        ensures (result == cents + more)
    {
        return cents + more;
    }
};

verified unsigned true_sum(Money a, Money b)
    expects (a.cents == 3u && b.cents == 4u)
    ensures (result == 7u)
{
    return (a + b).cents;
}

verified bool true_sign_is_only_a_name(Money a, Money b)
    expects (a.cents == 3u && b.cents == 4u)
    ensures (!result)
{
    return a < b;
}

verified bool false_sign_means_what_it_says(Money a, Money b)
    expects (a.cents == 3u && b.cents == 4u)
    ensures (result)
{
    return a < b;
}

verified bool true_not_equal_is_rewritten(Money a, Money b)
    expects (a.cents == 3u && b.cents == 4u)
    ensures (result)
{
    return a != b;
}

verified unsigned true_subscript(Money a)
    expects (a.cents == 3u)
    ensures (result == 15u)
{
    return a[5u];
}

verified unsigned true_tested(Money a)
    expects (a.cents == 0u)
    ensures (result == 2u)
{
    if (a) {
        return 1u;
    }
    return 2u;
}

verified unsigned true_called(Money a)
    expects (a.cents == 3u)
    ensures (result == 8u)
{
    return a(5u);
}

verified unsigned false_premise_of_the_operator(Money a, Money b)
    ensures (result == result)
{
    return (a + b).cents;
}

} // namespace operators
