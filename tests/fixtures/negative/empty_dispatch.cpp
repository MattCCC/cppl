// SPEC: CLASS-016, CLASS-017, CLASS-021, CONTRACT-014
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned kind() const
        ensures (result < 4u)
    {
        return 0u;
    }
};

struct Leaf final : Base {
    verified unsigned kind() const override
        ensures (result == 3u)
    {
        return 3u;
    }
};

verified unsigned static_body()
    ensures (result == 0u)
{
    const Leaf leaf;
    const Base& base = leaf;
    return base.kind();
}

struct Effect {
    Effect();
};

struct Derived : Effect {};

verified unsigned missed_construction()
    ensures (result == 1u)
{
    Derived derived;
    return 1u;
}
} // namespace
