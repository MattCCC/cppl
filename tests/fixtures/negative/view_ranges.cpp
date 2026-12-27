// SPEC: VERIFIED-043, VERIFIED-049, STDMODEL-016, STDMODEL-028, STDMODEL-029
#include <cstddef>
#include <span>
#include <string_view>

// The three original scenarios have a length bound alone.
namespace strings {
verified std::size_t true_view_drops_a_prefix(std::string_view v)
    expects (v.size() >= 2u)
    ensures (result == old(v.size()) - 2u)
{
    v.remove_prefix(2u);
    return v.size();
}
}

namespace views {
verified std::size_t true_first_part(std::span<const unsigned> s, std::size_t n)
    expects (n <= s.size())
    ensures (result == n)
{
    return s.first(n).size();
}

verified std::size_t true_rest_behind_a_part(std::span<const unsigned> s, std::size_t n)
    expects (n <= s.size())
    ensures (result == s.size() - n)
{
    return s.subspan(n).size();
}
}

using View = std::span<const unsigned>;

verified unsigned reads(View s)
    expects (valid_range(s) && !s.empty())
    ensures (result == result)
{
    return s[0];
}

verified void writes(std::span<unsigned> s)
    expects (valid_range(s) && !s.empty())
    ensures (true)
{
    s[0] = 4;
}

verified char after_prefix(std::string_view v)
    expects (valid_range(v) && v.size() >= 2u)
    ensures (result == result)
{
    v.remove_prefix(1u);
    return v[0];
}

verified bool stale(std::string_view v)
    expects (readable(v) && v.size() >= 2u)
    ensures (result)
{
    char before = v[0];
    v.remove_prefix(1u);
    return before == v[0];
}

verified std::size_t too_long(View s, std::size_t n)
    expects (valid_range(s))
    ensures (result == n)
{
    return s.first(n).size();
}

verified std::size_t too_far(View s, std::size_t n)
    expects (valid_range(s))
    ensures (result == s.size() - n)
{
    return s.subspan(n).size();
}

verified std::size_t past_end(std::string_view v)
    expects (valid_range(v))
    ensures (result == old(v.size()) - 1u)
{
    v.remove_prefix(1u);
    return v.size();
}

verified std::size_t invalidated(View s)
    expects (valid_range(s))
    ensures (result == 0u)
{
    unsafe { (void)s; }
    return s.first(0u).size();
}

verified std::size_t needs_range(View v)
    expects (valid_range(v))
    ensures (result == v.size())
{
    return v.first(v.size()).size();
}

verified std::size_t unrelated(View a, View b)
    expects (valid_range(a) && a.size() == b.size())
    ensures (result == b.size())
{
    return needs_range(b);
}

verified unsigned needs_read(View v)
    expects (readable(v) && !v.empty())
    ensures (result == result)
{
    return v[0];
}

verified unsigned insufficient(View v)
    expects (valid_range(v) && !v.empty())
    ensures (result == result)
{
    return needs_read(v);
}

verified void raw(const unsigned* p)
    expects (valid_range(p))
    ensures (true)
{}
