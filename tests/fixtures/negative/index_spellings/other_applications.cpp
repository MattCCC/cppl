// SPEC: REFINE-004, REFINE-010, REFINE-015, DEP-002
// The declaration names the family with one index, and its type has another:
// Clang leads to that type past an alias of a reference, past a reference to a
// reference, and past an alias whose type carries an attribute. The index that
// is written is no evidence of it, whether the contract would hold or not.
type Below(unsigned n) = unsigned where (self < n);

template <class T, unsigned N> using Skip = const Below<10u - N>&;

template <class> using SevenSlot = Below<7u>&;

template <unsigned N> using Rest = const Below<10u - N>&;

template <class> using Marked = Below<7u> [[clang::annotate_type("marked")]];

template <class> using MarkedView = const Below<7u> [[clang::annotate_type("marked")]]&;

template <class T> struct Held {
    using View = const Below<7u>&;
};

template <class T> using HeldView = typename Held<T>::View;

verified unsigned read_past_a_template(Skip<Below<1u>, 3u> value)
    ensures (result < 1u)
{
    return value;
}

verified void written_past_a_template(SevenSlot<Below<9u>> value)
    ensures (true)
{
    value = 8u;
}

verified unsigned read_past_a_reference(Rest<1u>& value)
    ensures (result < 1u)
{
    return value;
}

verified unsigned read_past_an_attribute(Marked<Below<1u>> value)
    ensures (result < 1u)
{
    return value;
}

verified unsigned read_past_both(MarkedView<Below<1u>> value)
    ensures (result < 1u)
{
    return value;
}

verified unsigned read_past_a_class(HeldView<Below<1u>> value)
    ensures (result < 1u)
{
    return value;
}

int main() {
    return 0;
}
