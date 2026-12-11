// SPEC: CLASS-015, CLASS-017
// An override's object model follows only bases that hold no storage: one
// whose base has data members is refused, and so stays a function a call
// through the base cannot rely on.
namespace {

struct Base {
    virtual ~Base() = default;
    unsigned value = 1u;

    virtual verified unsigned get() const
        ensures (result >= 1u)
    {
        return 1u;
    }
};

struct Derived final : Base {
    verified unsigned get() const override
        ensures (result == 2u)
    {
        return 2u;
    }
};

} // namespace

int main() {
    const Derived derived;
    return derived.get() == 2u ? 0 : 1;
}
