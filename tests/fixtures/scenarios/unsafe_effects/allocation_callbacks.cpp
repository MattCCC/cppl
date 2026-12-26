// SPEC: UNSAFE-005, STDMODEL-013, EXPR-002
// STANDARDS: c++17 c++20 c++23 c++26
#include <new>
#include <vector>

unsigned retries = 0u;

void recover() {
    ++retries;
}

// When x names retries, either allocation can change it.
verified unsigned false_reserve_preserves_referent(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned> values;
    values.reserve(8u);
    return x - before;
}

verified unsigned false_construction_preserves_referent(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned> values{1u, 2u};
    return x - before;
}

verified unsigned true_observation_preserves_referent(const unsigned& x, const std::vector<unsigned>& values)
    ensures (result == 0u)
{
    const unsigned before = x;
    if (values.empty()) {
        return x - before;
    }
    return x - before;
}

// The setter can be referenced indirectly, after the verified functions.
void install() {
    const auto set = &std::set_new_handler;
    set(recover);
}
