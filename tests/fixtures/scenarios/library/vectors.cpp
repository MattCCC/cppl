// SPEC: STDMODEL-006, STDMODEL-012, STDMODEL-013, DEFINEDBEHAVIOR-027
// A vector at its boundaries: empty, full, resized, moved from, copied.
#include <cstddef>
#include <utility>
#include <vector>

verified std::size_t true_starts_empty()
    ensures (result == 0u)
{
    const std::vector<unsigned> v;
    return v.size();
}

verified std::size_t true_grows_by_one()
    ensures (result == 2u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    v.push_back(2u);
    return v.size();
}

verified unsigned true_last_element()
    ensures (result == 2u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    v.push_back(2u);
    return v.back();
}

verified unsigned false_front_of_an_empty_vector()
    ensures (true)
{
    const std::vector<unsigned> v;
    return v.front();
}

verified void false_pop_from_an_empty_vector()
    ensures (true)
{
    std::vector<unsigned> v;
    v.pop_back();
}

verified unsigned false_index_at_the_size(const std::vector<unsigned>& v)
    ensures (true)
{
    return v[v.size()];
}

verified unsigned true_index_below_the_size(const std::vector<unsigned>& v, std::size_t i)
    expects (i < v.size())
    ensures (true)
{
    return v[i];
}

verified std::size_t true_push_then_pop()
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    v.push_back(2u);
    v.pop_back();
    return v.size();
}

verified unsigned true_copy_is_apart()
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    std::vector<unsigned> w = v;
    w[0] = 9u;
    return v[0];
}

verified unsigned false_copy_is_shared()
    ensures (result == 9u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    std::vector<unsigned> w = v;
    w[0] = 9u;
    return v[0];
}

verified std::size_t false_moved_from_keeps_its_size()
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    const std::vector<unsigned> w = std::move(v);
    return v.size();
}

verified std::size_t true_moved_into()
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    const std::vector<unsigned> w = std::move(v);
    return w.size();
}

verified std::size_t true_cleared()
    ensures (result == 0u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    v.clear();
    return v.size();
}

verified unsigned false_reference_survives_growth()
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(1u);
    const unsigned& first = v[0];
    v.push_back(2u);
    return first;
}

verified std::size_t true_loop_over_the_elements(const std::vector<unsigned>& v)
    ensures (result == v.size())
{
    std::size_t count = 0u;
    for (std::size_t i = 0u; i < v.size(); ++i)
        invariant (i <= v.size() && count == i)
        decreases (v.size() - i)
    {
        ++count;
    }
    return count;
}

// An `unsigned` starts again at 0 before a large vector ends.
verified unsigned false_narrow_count(const std::vector<unsigned>& v)
    ensures (result == v.size())
{
    unsigned count = 0u;
    for (std::size_t i = 0u; i < v.size(); ++i)
        invariant (i <= v.size() && count == static_cast<unsigned>(i))
        decreases (v.size() - i)
    {
        ++count;
    }
    return count;
}

verified bool false_size_minus_one_of_an_empty_vector(const std::vector<unsigned>& v)
    ensures (result == false)
{
    return 0u < v.size() - 1u;
}

// What a lambda called in a loop writes, the loop writes.
verified std::size_t true_size_stays_while_a_lambda_writes_an_element(unsigned n)
    expects (n <= 4u)
    ensures (result == 1u)
{
    std::vector<unsigned> v;
    v.push_back(7u);
    const auto set = [&v](unsigned value) {
        v[0u] = value;
    };
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && v.size() == 1u)
        decreases (n - i)
    {
        set(i);
    }
    return v.size();
}

verified unsigned false_element_stays_while_a_lambda_writes_it(unsigned n)
    expects (n <= 4u)
    ensures (result == 7u)
{
    std::vector<unsigned> v;
    v.push_back(7u);
    const auto set = [&v](unsigned value) {
        v[0u] = value;
    };
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && v.size() == 1u)
        decreases (n - i)
    {
        set(i);
    }
    return v[0u];
}
