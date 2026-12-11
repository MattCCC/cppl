// SPEC: CONTRACT-014, CLASS-006, CLASS-014, CLASS-016
// A call through a base interface runs whichever override the dynamic type
// selects, so every override is checked against the function it overrides,
// however its declaration says it is one: `override` and `final` are checked
// alike. This override's postcondition is weaker and that one's precondition
// stronger than the base's, so both are refused.
namespace {

struct Base {
    virtual ~Base() = default;

    virtual verified unsigned get(unsigned limit) const
        expects (limit > 0u)
        ensures (result < 10u)
    {
        return 1u;
    }
};

struct Derived : Base {
    verified unsigned get(unsigned limit) const override
        expects (limit > 0u)
        ensures (result < 20u)
    {
        return 12u;
    }
};

struct Final final : Base {
    verified unsigned get(unsigned limit) const final
        expects (limit > 5u)
        ensures (result < 10u)
    {
        return 3u;
    }
};

} // namespace

int main() {
    const Derived derived;
    const Final last;
    return static_cast<int>(derived.get(1u) + last.get(6u));
}
