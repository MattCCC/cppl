// SPEC: REFINEOBL-002
// A refined member of a braced list's value owes its refinement where the value
// enters it, returned or assigned, as a local's member does. The accepted
// counterpart is `returned_refined` in fixtures/braced_values.cpp.

type Small = unsigned where (self < 10u);

struct Held {
    Small s;
    unsigned t;
};

verified Held returned_wide(unsigned x)
    expects (x < 100u)
    ensures (true)
{
    return {x, 0u};
}

verified unsigned assigned_wide(unsigned x)
    expects (x < 100u)
    ensures (true)
{
    Held h{0u, 0u};
    h = {x, 0u};
    return h.t;
}

int main() {
    return 0;
}
