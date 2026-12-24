// What a copy holds is what the constructor or assignment that made it wrote:
// all members where the class declares neither, and whatever the body says where
// it does. A move is a constructor like any other.
//
// SPEC: STORAGE-007, STORAGE-008, CONSTRUCT-142, CONSTRUCT-143, CONSTRUCT-144

namespace copies_and_moves {

struct Plain {
    unsigned a;
    unsigned b;
};

// Its copies start from zero: nothing says that a copy is equal.
class Forgetful {
  public:
    unsigned a;
    unsigned b;

    verified explicit Forgetful(unsigned x)
        ensures (a == x && b == x)
        : a(x), b(x)
    {}
    verified Forgetful(const Forgetful& other)
        ensures (a == other.a && b == 0u)
        : a(other.a), b(0u)
    {}
};

// A move that empties the object it takes from.
class Holder {
  public:
    unsigned held;

    verified explicit Holder(unsigned x)
        ensures (held == x)
        : held(x)
    {}
    verified Holder(Holder&& other)
        ensures (held == old(other.held) && other.held == 0u)
        : held(other.held)
    {
        other.held = 0u;
    }
};

verified unsigned true_plain_copy_is_equal(Plain p)
    expects (p.a < 100u && p.b < 100u)
    ensures (result == p.a + p.b)
{
    const Plain q = p;
    return q.a + q.b;
}

verified unsigned true_plain_copy_is_apart(Plain p)
    ensures (result == p.a)
{
    Plain q = p;
    p.a = 0u;
    q.b = 1u;
    return q.a;
}

verified unsigned false_plain_copy_follows(Plain& p)
    ensures (result == p.a)
{
    const Plain q = p;
    p.a = 0u;
    p.b = q.a;
    return q.a;
}

verified unsigned true_plain_assignment(Plain& p, Plain q)
    ensures (result == q.b && p.a == q.a)
{
    p = q;
    return p.b;
}

verified unsigned true_forgetful_copy(unsigned x)
    ensures (result == x)
{
    const Forgetful f(x);
    const Forgetful g = f;
    return g.a + g.b;
}

verified unsigned false_forgetful_copy_is_equal(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    const Forgetful f(x);
    const Forgetful g = f;
    return g.a + g.b;
}

// No copy is made where the initializer is a temporary of the same type.
verified unsigned true_no_copy_of_a_temporary(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    const Forgetful f = Forgetful(x);
    return f.a + f.b;
}

verified unsigned true_moved_value_arrives(unsigned x)
    ensures (result == x)
{
    Holder from(x);
    const Holder to(static_cast<Holder&&>(from));
    return to.held;
}

verified unsigned true_moved_from_is_empty(unsigned x)
    ensures (result == 0u)
{
    Holder from(x);
    const Holder to(static_cast<Holder&&>(from));
    return from.held;
}

verified unsigned false_moved_from_keeps_its_value(unsigned x)
    ensures (result == x)
{
    Holder from(x);
    const Holder to(static_cast<Holder&&>(from));
    return from.held;
}

} // namespace copies_and_moves
