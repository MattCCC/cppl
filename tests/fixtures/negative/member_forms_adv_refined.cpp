// SPEC: CONSTRUCT-056
// Trailing return types written as `decltype` in a unit that declares a
// refinement, attacked (SPEC.md CONSTRUCT-056). `decltype` of a member's sum
// with a parameter and of two parameters' sum may name a refinement through a
// spelling this implementation does not follow, so each is refused by name
// where the type is written, before any claim is weighed, the claim true or
// not. `member_forms_adversarial.cpp` writes the type out.

type Small = unsigned where (self <= 100u);

struct Box {
    unsigned short v;

    verified auto sum(unsigned short w) const noexcept -> decltype(v + w)
        ensures (result <= 131070)
    {
        return v + w;
    }

    verified auto small() const -> Small
        expects (v <= 100u)
        ensures (true)
    {
        return v;
    }
};

verified auto add(unsigned short a, unsigned short b) -> decltype(a + b)
    ensures (result <= 131070)
{
    return a + b;
}
