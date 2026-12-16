// SPEC: CLASS-015, CLASS-017
// An override whose base runs a copy constructor of its own is refused: the
// base's members are not the derived object's as a copy of it would state them.
namespace {

struct Base {
    Base() = default;
    Base(const Base& other) : value(other.value) {}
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
