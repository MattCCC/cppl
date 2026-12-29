// A span over a `std::array` names that array's elements and no others: a
// write through it is a write to the array, a write to the array is seen
// through it, and another array is left alone.
//
// SPEC: STDMODEL-002, STDMODEL-014, STDMODEL-016
#include <array>
#include <cstddef>
#include <span>

namespace spans_over_arrays {

verified unsigned true_write_leaves_the_other_array()
    ensures (result == 12u)
{
    std::array<unsigned, 2> a{1u, 2u};
    std::array<unsigned, 2> b{10u, 20u};
    const std::span<unsigned> s(a);
    s[0] = 9u;
    return b[0] + a[1];
}

verified unsigned false_write_reaches_the_other_array()
    ensures (result == 9u)
{
    std::array<unsigned, 2> a{1u, 2u};
    std::array<unsigned, 2> b{10u, 20u};
    const std::span<unsigned> s(a);
    s[0] = 9u;
    return b[0];
}

verified unsigned true_array_write_is_seen_through_the_span()
    ensures (result == 7u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    a[2] = 7u;
    return s[2];
}

verified unsigned false_span_keeps_the_value_it_was_made_over()
    ensures (result == 3u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    a[2] = 7u;
    return s[2];
}

verified unsigned true_two_spans_of_one_array()
    ensures (result == 5u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    const std::span<unsigned> t(a);
    s[0] = 5u;
    return t[0];
}

verified unsigned false_second_span_has_elements_of_its_own()
    ensures (result == 1u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    const std::span<unsigned> t(a);
    s[0] = 5u;
    return t[0];
}

verified unsigned true_write_at_a_place_given_at_run_time(std::size_t i)
    expects (i < 3u)
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[i] = 4u;
    return a[i];
}

verified unsigned false_write_one_past_the_end(std::size_t i)
    expects (i <= 3u)
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[i] = 4u;
    return 4u;
}

verified unsigned true_first_and_last()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.front() + s.back();
}

verified unsigned false_last_is_the_middle()
    ensures (result == 3u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.front() + s.back();
}

verified std::size_t true_size_is_the_arrays()
    ensures (result == 3u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.size();
}

verified std::size_t false_size_is_one_less()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.size();
}

verified unsigned true_loop_writes_every_element()
    ensures (result == 0u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    std::size_t i = 0u;
    while (i < 3u)
        invariant (i <= 3u && (i == 0u || a[0] == 0u))
        decreases (3u - i)
    {
        s[i] = 0u;
        ++i;
    }
    return a[0];
}

verified unsigned false_loop_leaves_the_first_element()
    ensures (result == 1u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    std::size_t i = 0u;
    while (i < 3u)
        invariant (i <= 3u)
        decreases (3u - i)
    {
        s[i] = 0u;
        ++i;
    }
    return a[0];
}

verified unsigned true_written_twice_keeps_the_last()
    ensures (result == 8u)
{
    std::array<unsigned, 2> a{1u, 2u};
    const std::span<unsigned> s(a);
    s[1] = 6u;
    a[1] = 7u;
    s[1] = s[1] + 1u;
    return a[1];
}

verified unsigned false_written_twice_keeps_the_first()
    ensures (result == 7u)
{
    std::array<unsigned, 2> a{1u, 2u};
    const std::span<unsigned> s(a);
    s[1] = 6u;
    a[1] = 7u;
    s[1] = s[1] + 1u;
    return a[1];
}

} // namespace spans_over_arrays
