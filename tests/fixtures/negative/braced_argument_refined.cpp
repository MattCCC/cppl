// A refined member owes its predicate where a braced list handed to a call
// puts the element into it, positionally or by a designator.

type Small = unsigned where (self < 10u);

struct Limited {
    Small a;
    unsigned b;
};

verified unsigned limited(Limited l)
    expects (l.b < 1000u)
    ensures (result == l.a + l.b)
{
    return l.a + l.b;
}

verified unsigned positional(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return limited({x, 1u});
}

verified unsigned named(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return limited({.a = x, .b = 1u});
}

int main() {
    return static_cast<int>(positional(4u) + named(4u));
}
