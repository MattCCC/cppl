// An object with two bases holds one part for each, and one part of a virtual
// base however many ways lead to it. Names of the bases that are the same are
// two members.
//
// SPEC: CLASS-022, CONSTRUCT-148, CONSTRUCT-150

namespace {

struct Left {
    unsigned value;
    verified explicit Left(unsigned n)
        ensures (value == n)
        : value(n)
    {}
};
struct Right {
    unsigned value;
    verified explicit Right(unsigned n)
        ensures (value == n)
        : value(n)
    {}
};

struct Both : Left, Right {
    verified Both(unsigned l, unsigned r)
        ensures (Left::value == l && Right::value == r)
        : Left(l), Right(r)
    {}
};

verified unsigned true_two_parts(unsigned l, unsigned r)
    expects (l < 100u && r < 100u)
    ensures (result == l + r)
{
    const Both object(l, r);
    return object.Left::value + object.Right::value;
}

verified unsigned false_one_part(unsigned l, unsigned r)
    ensures (result == l)
{
    const Both object(l, r);
    return object.Right::value;
}

verified unsigned true_write_to_one_leaves_the_other(unsigned l, unsigned r)
    ensures (result == r)
{
    Both object(l, r);
    object.Left::value = 7u;
    return object.Right::value;
}

struct Base {
    unsigned value = 1u;
};
struct First : virtual Base {};
struct Second : virtual Base {};
struct Shared : First, Second {};

// One object of the virtual base: written through one way, read through the
// other.
verified unsigned true_virtual_base_is_one_object()
    ensures (result == 5u)
{
    Shared object;
    object.First::value = 5u;
    return object.Second::value;
}

verified unsigned false_virtual_base_is_two_objects()
    ensures (result == 1u)
{
    Shared object;
    object.First::value = 5u;
    return object.Second::value;
}

struct PlainFirst : Base {};
struct PlainSecond : Base {};
struct Twice : PlainFirst, PlainSecond {};

verified unsigned true_plain_base_is_two_objects()
    ensures (result == 1u)
{
    Twice object;
    object.PlainFirst::value = 5u;
    return object.PlainSecond::value;
}

verified unsigned false_plain_base_is_one_object()
    ensures (result == 5u)
{
    Twice object;
    object.PlainFirst::value = 5u;
    return object.PlainSecond::value;
}

} // namespace
