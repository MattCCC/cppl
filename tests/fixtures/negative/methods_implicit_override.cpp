// SPEC: CONTRACT-014, CLASS-014, CLASS-017
// A function overriding a virtual one is virtual whether or not it says so.
// Clang resolves that, and the check follows what Clang resolved rather than
// the words written: this override carries neither `virtual` nor `override`,
// and its postcondition is still checked against the base's.
namespace {

struct Base {
    virtual ~Base() = default;

    virtual verified unsigned get() const
        ensures (result == 1u)
    {
        return 1u;
    }
};

struct Derived : Base {
    verified unsigned get() const
        ensures (result == 2u)
    {
        return 2u;
    }
};

} // namespace

int main() {
    const Derived derived;
    return static_cast<int>(derived.get());
}
