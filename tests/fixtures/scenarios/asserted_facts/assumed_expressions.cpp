// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011, UB-001
// A fact an expression or a statement hands to the optimizer is no evidence, and
// neither is a point the author says is never reached.
#include <memory>
#include <utility>

verified unsigned false_builtin_unreachable(unsigned x)
    ensures (result == 1u)
{
    if (x == 0u) {
        __builtin_unreachable();
    }
    return 1u;
}

verified unsigned false_library_unreachable(unsigned x)
    ensures (result == 1u)
{
    if (x == 0u) {
        std::unreachable();
    }
    return 1u;
}

verified unsigned false_builtin_assume(unsigned x)
    ensures (result == 1u)
{
    __builtin_assume(x == 1u);
    return x;
}

verified unsigned false_assume(unsigned x)
    ensures (result == 1u)
{
    [[assume(x == 1u)]];
    return x;
}

verified unsigned false_assume_aligned(unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *std::assume_aligned<64>(p);
}

verified unsigned false_builtin_assume_aligned(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *static_cast<const unsigned*>(__builtin_assume_aligned(p, 64));
}

__attribute__((nothrow)) verified unsigned false_throws_as_nothrow(unsigned x)
    ensures (result == 1u)
{
    if (x == 0u) {
        throw 1;
    }
    return 1u;
}

__attribute__((nothrow)) verified unsigned true_throws_nothing(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned true_returns_one(unsigned x)
    ensures (result == 1u)
{
    return x == 1u ? x : 1u;
}
