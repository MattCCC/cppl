// SPEC: REFINE-001, REFINE-003, REFINE-010
// A refinement whose own name no declaration leads to: past an attribute of its
// base type, Clang gives the type behind it for every alias that leads there,
// and a reference has no value of its own that a predicate could restrict. Each
// write below would break the refinement without a word.
using Marked = unsigned [[clang::annotate_type("marked")]];

type Small = Marked where (self <= 100u);

type Below(unsigned n) = Marked where (self < n);

type SmallSlot = unsigned& where (self <= 100u);

type SlotBelow(unsigned n) = unsigned& where (self < n);

verified void past_an_attribute(Small& value)
    ensures (true)
{
    value = 200u;
}

verified void past_an_attribute_by_an_index(Below<7u>& value)
    ensures (true)
{
    value = 200u;
}

verified void of_a_reference(SmallSlot value)
    ensures (true)
{
    value = 200u;
}

verified void of_a_reference_by_an_index(SlotBelow<7u> value)
    ensures (true)
{
    value = 200u;
}

int main() {
    return 0;
}
