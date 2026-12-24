// SPEC: UNSAFE-005, EXPR-002
// A handler set with `std::set_new_handler` runs inside an allocation that
// finds no memory. When it returns, the allocation is tried again and may
// succeed, so the caller goes on after the handler changed what it reads.
#include <new>
#include <vector>

unsigned handled = 0u;

void release_a_reserve() {
    ++handled;
}

void install() {
    std::set_new_handler(release_a_reserve);
}

// Called with `handled` this returns 1 when the handler ran once.
verified unsigned false_growth_under_a_handler(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned> values;
    values.push_back(1u);
    return x - before;
}
