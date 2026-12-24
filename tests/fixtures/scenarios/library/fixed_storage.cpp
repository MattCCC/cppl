// SPEC: STDMODEL-011, STDOBL-014, DEFINEDBEHAVIOR-006
// Arrays, spans, pairs and tuples.
#include <array>
#include <cstddef>
#include <span>
#include <tuple>
#include <utility>

verified unsigned true_array_element()
    ensures (result == 3u)
{
    const std::array<unsigned, 3> a{1u, 2u, 3u};
    return a[2];
}

verified unsigned false_array_element_at_the_end()
    ensures (true)
{
    const std::array<unsigned, 3> a{1u, 2u, 3u};
    return a[a.size()];
}

verified unsigned true_rest_of_an_array_is_zero()
    ensures (result == 0u)
{
    const std::array<unsigned, 3> a{1u};
    return a[1] + a[2];
}

verified unsigned true_plain_array_rest_is_zero()
    ensures (result == 0u)
{
    const unsigned a[4] = {1u};
    return a[3];
}

verified unsigned false_plain_array_past_the_end(std::size_t i)
    expects (i <= 4u)
    ensures (true)
{
    const unsigned a[4] = {1u};
    return a[i];
}

verified unsigned true_plain_array_within(std::size_t i)
    expects (i < 4u)
    ensures (result <= 4u)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return a[i];
}

verified unsigned true_span_of_a_part(std::span<const unsigned> s)
    expects (readable(s) && s.size() > 2u)
    ensures (true)
{
    return s[1];
}

verified unsigned false_span_without_a_size(std::span<const unsigned> s)
    expects (readable(s))
    ensures (true)
{
    return s[0];
}

verified unsigned true_pair_members()
    ensures (result == 3u)
{
    const std::pair<unsigned, unsigned> p{1u, 2u};
    return p.first + p.second;
}

verified unsigned true_structured_binding()
    ensures (result == 3u)
{
    const std::pair<unsigned, unsigned> p{1u, 2u};
    const auto [a, b] = p;
    return a + b;
}

verified unsigned true_binding_by_reference_writes()
    ensures (result == 9u)
{
    std::pair<unsigned, unsigned> p{1u, 2u};
    auto& [a, b] = p;
    a = 9u;
    return p.first;
}

verified unsigned true_binding_by_value_copies()
    ensures (result == 1u)
{
    std::pair<unsigned, unsigned> p{1u, 2u};
    auto [a, b] = p;
    a = 9u;
    return p.first;
}

verified unsigned true_tuple_element()
    ensures (result == 2u)
{
    const std::tuple<unsigned, unsigned, bool> t{1u, 2u, true};
    return std::get<1>(t);
}

verified unsigned false_tuple_elements_exchanged()
    ensures (result == 1u)
{
    const std::tuple<unsigned, unsigned, bool> t{1u, 2u, true};
    return std::get<1>(t);
}
