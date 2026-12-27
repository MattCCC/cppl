// SPEC: CLASS-015, CLASS-022, CLASS-023, CLASS-024, CONSTRUCT-148, CONSTRUCT-150, EXPR-001
struct Base {
    unsigned tag;
    verified unsigned read() const
        ensures (result == tag)
    {
        return tag;
    }
};

struct Derived : Base {
    unsigned tag;
};

verified Derived snapshot(unsigned first, unsigned second)
    ensures (result.Base::tag == first && result.tag == second)
{
    const Derived object{{first}, second};
    return object;
}

verified unsigned projected(unsigned first, unsigned second)
    ensures (result == second)
{
    return snapshot(first, second).tag;
}

verified unsigned prefix(unsigned first, unsigned second)
    ensures (result == first)
{
    const Derived object{{first}, second};
    const Base& base = object;
    return base.read();
}

struct Right {
    unsigned tag;
};

struct Both : Base, Right {};

verified unsigned preserved(unsigned left, unsigned right)
    ensures (result == right)
{
    Both object{{left}, {right}};
    object.Base::tag = 11u;
    return object.Right::tag;
}

int main() {
    return projected(2u, 3u) == 3u && prefix(2u, 3u) == 2u && preserved(2u, 3u) == 3u ? 0 : 1;
}
