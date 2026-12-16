// SPEC: STMT-002, STMT-003, STMT-005, LOOP-004, CLASS-020
// The claims of `fixtures/head_initializers.cpp`, each made as if the
// init-statement of a `switch` or a range-based `for` were dropped, run after
// the condition, declared nothing that hides a name outside it, or held an
// object nothing destroys. `negative/head_initializers.sh` refuses each.
#include <vector>

struct Gate {
    unsigned open;

    verified explicit Gate(unsigned value)
        ensures (open == value) : open(value) {}

    verified ~Gate()
        expects (open == 0u)
        ensures (old(open) == 0u)
    {}
};

verified unsigned advance(unsigned& value)
    expects (value < 1000u)
    ensures (result == old(value) && value == old(value) + 1u)
{
    const unsigned before = value;
    value = value + 1u;
    return before;
}

verified unsigned dropped(const unsigned& x)
    ensures (result == 0u)
{
    unsigned y = 0u;
    switch (y = 7u; x) {
        case 1u:
            return 0u;
    }
    return y;
}

verified unsigned late(const unsigned& x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned n = x;
    switch (const unsigned before = advance(n); n) {
        case 0u:
            return before;
        default:
            return n;
    }
}

verified unsigned hidden(const unsigned& x)
    ensures (result == x)
{
    const unsigned y = x;
    switch (const unsigned y = 3u; x) {
        default:
            return y;
    }
}

verified unsigned left_open(const unsigned& x)
    ensures (result == x)
{
    switch (Gate gate(1u); x) {
        case 0u:
            gate.open = 0u;
            break;
        default:
            break;
    }
    return x;
}

verified unsigned dropped_from_range(const std::vector<unsigned>& values)
    ensures (result == 0u)
{
    unsigned sum = 0u;
    unsigned last = 0u;
    for (sum = 5u; unsigned value : values) {
        last = value;
    }
    return sum;
}

verified unsigned past_the_limit(const std::vector<unsigned>& values)
    ensures (result <= 10u)
{
    unsigned last = 0u;
    for (const unsigned limit = 10u; unsigned value : values)
        invariant (last <= limit)
    {
        last = value;
    }
    return last;
}

int main() {
    return 0;
}
