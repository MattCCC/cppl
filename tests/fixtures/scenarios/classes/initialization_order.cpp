// Members are initialized in the order they are declared, whatever order the
// constructor writes, bases before them, and an initializer the constructor
// writes replaces the default one ([class.base.init]/13).
//
// SPEC: CLASS-004, CONTRACT-011, CONSTRUCT-140, DEFINEDBEHAVIOR-010
// FLAGS: -Wno-reorder-ctor -Wno-uninitialized

namespace initialization_order {

class InOrder {
  public:
    unsigned first;
    unsigned second;

    verified explicit InOrder(unsigned x)
        expects (x < 100u)
        ensures (first == x && second == x + 1u)
        : first(x), second(first + 1u)
    {}
};

// `first` is initialized before `second`, so it reads a member without a value.
class false_reads_a_later_member {
  public:
    unsigned first;
    unsigned second;

    verified explicit false_reads_a_later_member(unsigned x)
        expects (x < 100u)
        ensures (first == x + 1u && second == x)
        : second(x), first(second + 1u)
    {}
};

class Defaults {
  public:
    unsigned given = 7u;
    unsigned replaced = 7u;
    unsigned next = replaced + 1u;

    verified explicit Defaults(unsigned x)
        expects (x < 100u)
        ensures (given == 7u && replaced == x && next == x + 1u)
        : replaced(x)
    {}
};

class false_default_survives {
  public:
    unsigned given = 7u;
    unsigned replaced = 7u;

    verified explicit false_default_survives(unsigned x)
        ensures (replaced == 7u)
        : replaced(x)
    {}
};

class Delegating {
  public:
    unsigned value;

    verified Delegating(unsigned x, unsigned y)
        expects (x < 100u && y < 100u)
        ensures (value == x + y)
        : value(x + y)
    {}
    verified explicit Delegating(unsigned x)
        expects (x < 100u)
        ensures (value == x + 2u)
        : Delegating(x, 1u)
    {
        value += 1u;
    }
};

verified unsigned true_in_order()
    ensures (result == 4u)
{
    const InOrder object(3u);
    return object.second;
}

verified unsigned true_default_and_replacement()
    ensures (result == 13u)
{
    const Defaults object(5u);
    return object.given + object.next;
}

verified unsigned false_default_wins()
    ensures (result == 15u)
{
    const Defaults object(5u);
    return object.given + object.next;
}

verified unsigned true_body_runs_after_the_other_constructor()
    ensures (result == 7u)
{
    const Delegating object(5u);
    return object.value;
}

verified unsigned false_body_of_the_first_constructor_is_skipped()
    ensures (result == 6u)
{
    const Delegating object(5u);
    return object.value;
}

} // namespace initialization_order
