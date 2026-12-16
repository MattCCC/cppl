// SPEC: STMT-003, STMT-005, STDMODEL-019
// An init-statement in the head of a `switch` whose body is no block, where the
// analysis cannot tell the body ends, and one in that of a range-based `for`:
// libclang lists neither, and each is refused by name.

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
    for (last = 5u; unsigned value : values) {
        last = value;
        last = 0u;
    }
    return last;
}

int main() {
    return 0;
}
