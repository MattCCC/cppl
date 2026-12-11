// SPEC: CLASS-018, TERMINATION-007
// Recursion is verified only where every call within it descends a measure,
// and none is compared across the overrides a dispatched call may run: a
// recursion a call through a virtual function closes is refused.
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
