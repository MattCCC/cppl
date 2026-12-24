// Which function a name means is C++'s to decide: the namespaces of the
// arguments are searched, a using declaration brings a name in, a hidden name is
// not found, and a default argument is the one visible at the call.
//
// SPEC: EXPR-001, TEMPLATE-001, CONSTRUCT-008, CONSTRUCT-115

namespace library {

struct Token {
    unsigned id;
};

verified unsigned weight(Token)
    ensures (result == 1u)
{
    return 1u;
}

namespace inner {

verified unsigned weight(unsigned)
    ensures (result == 2u)
{
    return 2u;
}

} // namespace inner
} // namespace library

namespace lookup {

verified unsigned weight(unsigned)
    ensures (result == 3u)
{
    return 3u;
}

// Found through the type of its argument.
verified unsigned true_found_by_its_argument(library::Token t)
    ensures (result == 1u)
{
    return weight(t);
}

verified unsigned true_found_here(unsigned n)
    ensures (result == 3u)
{
    return weight(n);
}

verified unsigned false_found_elsewhere(unsigned n)
    ensures (result == 2u)
{
    return weight(n);
}

verified unsigned true_brought_in(unsigned n)
    ensures (result == 2u)
{
    using library::inner::weight;
    return weight(n);
}

verified unsigned false_brought_in(unsigned n)
    ensures (result == 3u)
{
    using library::inner::weight;
    return weight(n);
}

verified unsigned true_qualified(unsigned n)
    ensures (result == 5u)
{
    return library::inner::weight(n) + lookup::weight(n);
}

// Better match, not first declared.
verified unsigned chosen(long long)
    ensures (result == 1u)
{
    return 1u;
}
verified unsigned chosen(unsigned long long)
    ensures (result == 2u)
{
    return 2u;
}
template <class T>
verified unsigned chosen(T)
    ensures (result == 3u)
{
    return 3u;
}

verified unsigned true_exact_match(long long n)
    ensures (result == 1u)
{
    return chosen(n);
}

verified unsigned true_template_matches_better(int n)
    ensures (result == 3u)
{
    return chosen(n);
}

verified unsigned false_conversion_is_preferred(int n)
    ensures (result == 1u)
{
    return chosen(n);
}

struct Outer {
    unsigned value;
    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};
struct Hiding : Outer {
    unsigned value;
};

verified unsigned true_member_hides_the_base(Hiding h)
    expects (h.value == 1u && h.Outer::value == 2u)
    ensures (result == 1u)
{
    return h.value;
}

verified unsigned true_base_reads_its_own(Hiding h)
    expects (h.value == 1u && h.Outer::value == 2u)
    ensures (result == 2u)
{
    return h.read();
}

verified unsigned false_base_reads_the_hiding_one(Hiding h)
    expects (h.value == 1u && h.Outer::value == 2u)
    ensures (result == 1u)
{
    return h.read();
}

} // namespace lookup
