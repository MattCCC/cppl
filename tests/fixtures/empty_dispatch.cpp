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

verified unsigned via_base()
    ensures (result < 4u)
{
    const Leaf leaf;
    const Base& base = leaf;
    return base.kind();
}

verified unsigned direct()
    ensures (result == 3u)
{
    const Leaf leaf;
    return leaf.kind();
}
} // namespace

int main() {
    return via_base() == 3u && direct() == 3u ? 0 : 1;
}
