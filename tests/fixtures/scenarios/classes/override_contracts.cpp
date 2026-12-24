// SPEC: CLASS-014, CONTRACT-014
// An override is owed to do what callers through the base were promised, for
// every call they may make.

namespace {

struct Account {
    unsigned balance = 0u;

    virtual ~Account() = default;

    virtual verified unsigned limit(unsigned amount) const
        expects (amount <= 100u)
        ensures (result <= 100u)
    {
        return amount;
    }
};

struct Generous : Account {
    verified unsigned limit(unsigned amount) const override
        expects (amount <= 200u)
        ensures (result <= 50u)
    {
        return amount / 4u;
    }
};

// Asks for more than callers through the base owe.
struct Demanding : Account {
    verified unsigned false_limit_expects_more(unsigned amount) const
        expects (amount <= 100u)
        ensures (result <= 100u)
    {
        return limit(amount + 50u);
    }
};

} // namespace

verified unsigned true_call_through_the_base(const Account& a)
    ensures (result <= 100u)
{
    return a.limit(100u);
}

verified unsigned false_call_outside_the_base_contract(const Account& a)
    ensures (result <= 100u)
{
    return a.limit(150u);
}

verified unsigned true_call_on_the_derived_object()
    ensures (result <= 50u)
{
    const Generous g;
    return g.limit(200u);
}

verified unsigned false_derived_promise_through_the_base(const Account& a)
    ensures (result <= 50u)
{
    return a.limit(100u);
}
