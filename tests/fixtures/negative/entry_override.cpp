// SPEC: CONTRACT-014, VERIFIED-031
// An override owes the base's postcondition at the entry values the call was
// made with (SPEC.md 11.4, 11.11). This one guarantees only that `x` does not
// decrease, which does not establish that it grew by one.
namespace {

struct Stepper {
    virtual ~Stepper() = default;

    verified virtual void advance(unsigned& x) const
        expects (x < 10u)
        ensures (x == old(x) + 1u)
    {
        x = x + 1u;
    }
};

struct Weak : Stepper {
    verified void advance(unsigned& x) const override
        expects (x < 10u)
        ensures (x >= old(x))
    {
        x = x + 1u;
    }
};

} // namespace

int main() {
    const Weak weak;
    unsigned value = 0u;
    weak.advance(value);
    return static_cast<int>(value);
}
