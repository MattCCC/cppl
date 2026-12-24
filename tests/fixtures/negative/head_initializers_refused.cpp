// SPEC: STMT-003, STMT-005, STDMODEL-019
// An init-statement in the head of a `switch` or a range-based `for` whose body
// the analysis cannot tell the end of: libclang lists neither, and each is
// refused by name, in an unsafe block too.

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
        do {
            last = value;
            last = 0u;
        } while (false);
    return last;
}

verified unsigned in_an_unsafe_block()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        const int values[2] = {1, 2};
        for (x = 5u; const int value : values)
            do {
                (void)value;
            } while (false);
    }
    return x;
}

verified unsigned selected_in_an_unsafe_block()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        switch (x = 5u; x)
        case 5u:
            x = x + 0u;
    }
    return x;
}

int main() {
    return 0;
}
