// A string's length counts its characters without the one that ends it, `[]` at
// the length names that one and past it nothing, and a view keeps no copy.
//
// SPEC: STDMODEL-007, STDMODEL-013, STDOBL-018, DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-009
#include <cstddef>
#include <string>
#include <string_view>

namespace strings {

verified std::size_t true_filled_length(std::size_t n)
    expects (n < 100u)
    ensures (result == n)
{
    const std::string s(n, 'x');
    return s.size();
}

verified bool true_default_is_empty()
    ensures (result)
{
    const std::string s;
    return s.empty();
}

verified char true_reads_inside(const std::string& s, std::size_t i)
    expects (i < s.size())
    ensures (result == result)
{
    return s[i];
}

// The character at the length is the end mark, and may be read.
verified char true_reads_the_end_mark(const std::string& s)
    ensures (result == '\0')
{
    return s[s.size()];
}

verified char false_reads_behind_the_end_mark(const std::string& s)
    ensures (result == result)
{
    return s[s.size() + 1u];
}

verified char false_reads_the_first_of_none(const std::string& s)
    ensures (result == result)
{
    return s.front();
}

verified char true_reads_the_first(const std::string& s)
    expects (!s.empty())
    ensures (result == result)
{
    return s.front();
}

verified std::size_t true_push_back_grows(std::string s)
    expects (s.size() < 100u)
    ensures (result == old(s.size()) + 1u)
{
    s.push_back('x');
    return s.size();
}

verified std::size_t false_push_back_keeps_the_length(std::string s)
    expects (s.size() < 100u)
    ensures (result == old(s.size()))
{
    s.push_back('x');
    return s.size();
}

verified std::size_t true_clear_empties(std::string s)
    ensures (result == 0u)
{
    s.clear();
    return s.size();
}

verified void false_pops_from_none(std::string& s)
    ensures (s.size() == old(s.size()) - 1u)
{
    s.pop_back();
}

// SPEC: STDMODEL-028, STDOBL-018
verified char true_view_reads_inside(std::string_view v, std::size_t i)
    expects (readable(v))
    expects (i < v.size())
    ensures (result == result)
{
    return v[i];
}

// A view has no end mark of its own.
verified char false_view_reads_its_length(std::string_view v)
    ensures (result == result)
{
    return v[v.size()];
}

// SPEC: STDMODEL-029, VERIFIED-049
verified std::size_t true_view_drops_a_prefix(std::string_view v)
    expects (valid_range(v))
    expects (v.size() >= 2u)
    ensures (result == old(v.size()) - 2u)
{
    v.remove_prefix(2u);
    return v.size();
}

verified std::size_t false_view_drops_more_than_it_has(std::string_view v)
    ensures (result == old(v.size()) - 2u)
{
    v.remove_prefix(2u);
    return v.size();
}

} // namespace strings
