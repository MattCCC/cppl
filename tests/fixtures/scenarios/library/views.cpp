// A `std::span` names elements that belong to someone else: a write through it
// is a write to them, a part of it must lie within it, and it stays bound to the
// storage the owner had when it was made.
//
// SPEC: STDMODEL-002, STDMODEL-014, STDMODEL-016, STDOBL-015, DEFINEDBEHAVIOR-006
#include <array>
#include <cstddef>
#include <span>
#include <vector>

namespace views {

verified unsigned true_reads_inside(std::span<const unsigned> s, std::size_t i)
    expects (readable(s) && i < s.size())
    ensures (result == result)
{
    return s[i];
}

verified unsigned false_reads_at_its_size(std::span<const unsigned> s)
    expects (readable(s))
    ensures (result == result)
{
    return s[s.size()];
}

verified unsigned false_reads_the_first_of_none(std::span<const unsigned> s)
    expects (readable(s))
    ensures (result == result)
{
    return s.front();
}

// SPEC: STDMODEL-029, VERIFIED-049
verified std::size_t true_first_part(std::span<const unsigned> s, std::size_t n)
    expects (valid_range(s))
    expects (n <= s.size())
    ensures (result == n)
{
    return s.first(n).size();
}

verified std::size_t false_first_part_is_longer(std::span<const unsigned> s, std::size_t n)
    ensures (result == n)
{
    return s.first(n).size();
}

verified std::size_t true_rest_behind_a_part(std::span<const unsigned> s, std::size_t n)
    expects (valid_range(s))
    expects (n <= s.size())
    ensures (result == s.size() - n)
{
    return s.subspan(n).size();
}

verified unsigned true_writes_the_array()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[1] = 9u;
    return a[1];
}

verified unsigned false_writes_a_copy()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[1] = 9u;
    return a[1];
}

// The vector may have moved its elements when it grew.
verified unsigned false_reads_after_growth(std::vector<unsigned> v)
    expects (v.size() == 1u)
    ensures (result == result)
{
    const std::span<unsigned> s(v);
    v.push_back(2u);
    return s[0];
}

verified unsigned true_made_again_after_growth(std::vector<unsigned> v)
    expects (v.size() == 1u)
    ensures (result == result)
{
    v.push_back(2u);
    const std::span<unsigned> s(v);
    return s[0];
}

} // namespace views
