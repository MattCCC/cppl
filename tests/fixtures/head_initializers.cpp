// SPEC: STMT-002, STMT-003, CLASS-020, CONSTRUCT-141
// A `switch` whose head begins with an init-statement (C++ [stmt.switch]). The
// init-statement runs once, before the condition is evaluated; what it declares
// is in scope through the whole statement, hides a name outside it, and is
// destroyed where the statement is left, on every path. Every claim here is proven;
// `negative/head_initializers_claims.cpp` claims the values these programs
// would have were the init-statement dropped, run late or left out of scope,
// and `negative/head_initializers.sh` refuses each.
#include <cstdio>

struct Gate {
    unsigned open;

    verified explicit Gate(unsigned value)
        ensures (open == value)
        : open(value)
    {}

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

// An expression, run before the condition and kept after the switch.
verified unsigned assigned(unsigned x)
    ensures (result == (x == 1u ? 8u : 7u))
{
    unsigned y = 0u;
    switch (y = 7u; x) {
        case 1u:
            return y + 1u;
    }
    return y;
}

// A declaration whose initializer calls, in scope in the condition and in
// each case.
verified unsigned declared(unsigned x)
    expects (x < 100u)
    ensures (result == x * 10u + 1u)
{
    unsigned n = x;
    switch (const unsigned before = advance(n); before % 3u) {
        case 0u:
            return before * 10u + (n - before);
        default:
            return before * 10u + n - before;
    }
}

// The name the init-statement declares hides the one outside.
verified unsigned hidden(unsigned x)
    ensures (result == x)
{
    const unsigned y = x;
    unsigned seen = 0u;
    switch (const unsigned y = 3u; x) {
        case 0u:
            seen = y;
            break;
        default:
            seen = y + 1u;
            break;
    }
    return seen >= 3u ? y : 0u;
}

// An object declared there is destroyed where the switch is left, whichever
// case runs, so its destructor's precondition is owed on each path.
verified unsigned guarded(unsigned x)
    ensures (result == (x == 0u ? 1u : 2u))
{
    unsigned seen = 0u;
    switch (Gate gate(1u); x) {
        case 0u:
            gate.open = 0u;
            seen = 1u;
            break;
        default:
            gate.open = 0u;
            return 2u;
    }
    return seen;
}

// A condition variable beside an init-statement, and a switch in a case of
// another, each with one of its own.
verified unsigned nested(unsigned x)
    expects (x < 100u)
    ensures (result == x + 3u)
{
    switch (const unsigned one = 1u; const unsigned sum = x + one) {
        case 1u:
            return sum + 2u;
        default:
            switch (const unsigned two = one + 1u; x) {
                case 5u:
                    return 8u;
                default:
                    return sum + two;
            }
    }
}

int main() {
    std::printf("%u %u\n", assigned(1u), assigned(2u));
    std::printf("%u %u\n", declared(3u), declared(4u));
    std::printf("%u %u\n", hidden(0u), hidden(9u));
    std::printf("%u %u\n", guarded(0u), guarded(1u));
    std::printf("%u %u %u\n", nested(0u), nested(5u), nested(6u));
    return 0;
}
