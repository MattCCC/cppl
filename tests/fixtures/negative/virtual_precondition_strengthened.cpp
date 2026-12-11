// SPEC: CONTRACT-014, CLASS-006, BOUNDARYEX-006, CORPUS-030
// A caller through the base may call with `x == 1`, which the base's
// precondition admits, so an override requiring `x > 10` would strengthen the
// precondition the caller was promised (SPEC.md O.7). Its accepted half is
// fixtures/virtual_functions.cpp, whose overrides weaken it.
namespace {

struct Base {
    virtual ~Base() = default;

    virtual verified unsigned f(unsigned x) const
        expects (x > 0u)
        ensures (result > 0u)
    {
        return x;
    }
};

struct Derived final : Base {
    verified unsigned f(unsigned x) const override
        expects (x > 10u)
        ensures (result > 0u)
    {
        return x;
    }
};

verified unsigned call(const Base& base)
    ensures (result > 0u)
{
    return base.f(1u);
}

} // namespace

int main() {
    const Derived derived;
    return call(derived) == 1u ? 0 : 1;
}
