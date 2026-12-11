// `throw` on a verified path (SPEC.md 33, EXCEPT-001, Annex K.1).
//
// `ensures` describes normal return only, so a path that throws owes no
// postcondition; every path that returns still owes it, and evaluating a
// thrown value owes what any evaluation owes. Each function below holds its
// contract only because the paths that would break it throw instead.

#include <iostream>
#include <stdexcept>

verified int nonnegative(int x)
    ensures (result == x && result >= 0)
{
    if (x < 0)
        throw std::invalid_argument("negative");
    return x;
}

enum class Error { too_large, too_small };

verified unsigned below_hundred(unsigned x)
    ensures (result < 100u)
{
    if (x >= 100u) {
        throw Error::too_large;
    }
    return x;
}

// The thrown value is evaluated, so its addition owes that it fits: the
// precondition is what shows it.
verified int successor(int x)
    expects (x < 1000)
    ensures (result == x + 1 && result > 0)
{
    if (x < 0)
        throw x + 1;
    return x + 1;
}

// A loop whose iteration may throw: the invariant is owed on the paths that
// continue the loop, and the path that throws leaves it.
verified unsigned counted(unsigned n)
    expects (n <= 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 7u && n == 9u)
            throw std::runtime_error("eight of nine");
        i = i + 1u;
    }
    return i;
}

// No path of this body returns normally, so its postcondition is owed on no
// path and holds vacuously (SPEC.md CLASS-002): it states nothing of what the
// function returns. It is verified because the thrown value's addition owes
// that it fits, and the trust report lists the contract as holding vacuously.
verified int never_returns(int x)
    expects (x < 1000)
    ensures (result == 0)
{
    throw x + 1;
}

// A caller continues only on its callee's normal return, where the callee's
// contract holds.
verified int doubled(int x)
    expects (x < 1000)
    ensures (result >= 0)
{
    const int checked = nonnegative(x);
    return checked + checked;
}

int main() {
    int caught = 0;
    try {
        static_cast<void>(nonnegative(-1));
    } catch (const std::invalid_argument&) {
        ++caught;
    }
    try {
        static_cast<void>(below_hundred(100u));
    } catch (Error error) {
        caught += error == Error::too_large ? 1 : 0;
    }
    try {
        static_cast<void>(successor(-5));
    } catch (int value) {
        caught += value == -4 ? 1 : 0;
    }
    try {
        static_cast<void>(counted(9u));
    } catch (const std::runtime_error&) {
        ++caught;
    }
    std::cout << caught << ' ' << doubled(20) << ' ' << counted(10u) << '\n';
    return 0;
}
