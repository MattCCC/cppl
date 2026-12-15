// SPEC: CLASS-018, CLASS-021, TERMINATION-007
// Recursion is verified only where every call within it descends a measure. One
// closed by a call through a virtual function needs a measure on each override
// the call may run, checked against its base's: none here states any, so the
// recursion is refused.
namespace {

struct Node;

verified unsigned walk(const Node& node)
    ensures (result >= 0u);

struct Node {
    virtual ~Node() = default;

    virtual verified unsigned size(const Node& other) const
        ensures (result >= 0u)
    {
        return 0u;
    }
};

struct Pair final : Node {
    verified unsigned size(const Node& other) const override
        ensures (result >= 0u)
    {
        return walk(other);
    }
};

verified unsigned walk(const Node& node)
    ensures (result >= 0u)
{
    return node.size(node);
}

} // namespace

int main() {
    const Node node;
    return walk(node) == 0u ? 0 : 1;
}
