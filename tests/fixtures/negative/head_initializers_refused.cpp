// SPEC: STMT-003, STMT-005, LOOP-004
// An init-statement in the head of a `switch` whose body is no block, and in
// that of a range-based `for` whose body is a selection: each is refused by
// name, since libclang lists no init-statement and the analysis writes one as a
// statement of its own only where it can tell where the body ends.
#include <vector>

verified unsigned labeled(unsigned x)
    ensures (result == 1u)
{
    switch (unsigned y = x; y)
        case 1u:
            return y;
    return 1u;
}

verified unsigned selected(const std::vector<unsigned>& values)
    ensures (result == 0u)
{
    unsigned last = 0u;
    for (last = 5u; unsigned value : values)
        if (value == 1u) {
            last = 0u;
        }
    return last;
}

int main() {
    return 0;
}
