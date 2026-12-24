// SPEC: CORRECT-001, CORRECT-002, CORRECT-005, CORRECT-007
// A loop that need not end, in each form a verified function may have one. Each
// contract states what holds where the function returns, and nothing states that
// it returns: every one of these returns for an even number, and none of them
// for an odd one, whatever Clang makes of a loop that computes nothing.
// tests/e2e/unending_loops.sh calls the function named by the first argument
// with the number given by the second.
#include "steps.hpp"

#include <cstdio>
#include <cstdlib>
#include <cstring>

verified unsigned stepped_while(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

verified unsigned stepped_for(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    for (unsigned i = 0u; i != n; i = i + 2u)
        invariant (i % 2u == 0u)
    {
    }
    return 1u;
}

verified unsigned stepped_do(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    do
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    } while (i != n);
    return 1u;
}

// A loop that states nothing at all.
verified unsigned counted_down(unsigned n)
    ensures (result == 1u)
{
    while (n != 0u) {
        n = n - 2u;
    }
    return 1u;
}

verified unsigned stepped_lambda(unsigned n)
    ensures (result == 1u)
{
    const auto count_down = [](unsigned m) {
        while (m != 0u) {
            m = m - 2u;
        }
        return 1u;
    };
    return count_down(n);
}

// No loop of its own: it returns where the function it calls does.
verified unsigned calls_stepped(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    return stepped_while(n);
}

int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const auto named = [form = argv[1]](const char* name) {
        return std::strcmp(form, name) == 0;
    };
    const unsigned n = static_cast<unsigned>(std::strtoul(argv[2], nullptr, 10));
    unsigned returned = 0u;
    if (named("while")) {
        returned = stepped_while(n);
    } else if (named("for")) {
        returned = stepped_for(n);
    } else if (named("do")) {
        returned = stepped_do(n);
    } else if (named("bare")) {
        returned = counted_down(n);
    } else if (named("lambda")) {
        returned = stepped_lambda(n);
    } else if (named("caller")) {
        returned = calls_stepped(n);
    } else if (named("inline")) {
        returned = stepped_inline(n);
    } else if (named("template")) {
        returned = stepped_template<unsigned>(n);
    } else if (named("member")) {
        returned = Wheel<unsigned>{}.stepped(n);
    }
    std::printf("%s returned %u for %u\n", argv[1], returned, n);
    return returned == 1u ? 0 : 1;
}
