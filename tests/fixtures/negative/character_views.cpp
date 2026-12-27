// SPEC: STDMODEL-010, STDMODEL-012, STDMODEL-016, STDOBL-018, VERIFIED-043
#include <cstddef>
#include <string_view>

namespace strings {
// Original unguarded scenario. The index establishes no lifetime.
verified char true_view_reads_inside(std::string_view v, std::size_t i)
    expects (i < v.size())
    ensures (result == result)
{
    return v[i];
}
} // namespace strings

verified char past_end(std::string_view v)
    expects (readable(v))
    ensures (result == result)
{
    return v[v.size()];
}

verified char first(std::string_view v)
    expects (readable(v) && !v.empty())
    ensures (result == result)
{
    return v[0];
}

verified char wrong_view(std::string_view a, std::string_view b)
    expects (readable(a) && !b.empty() && a.size() == b.size())
    ensures (result == result)
{
    return first(b);
}

verified void writes(std::string_view v)
    expects (writable(v))
    ensures (true)
{}

verified void count(std::string_view v)
    expects (readable(v, 1u))
    ensures (true)
{}

// SPEC: VERIFIED-046
verified void guarded(std::string_view v)
    expects (v == nullptr || readable(v))
    ensures (true)
{}

verified char invalidated(std::string_view v)
    expects (readable(v) && !v.empty())
    ensures (result == result)
{
    unsafe { (void)v; }
    return v[0];
}

verified bool unsupported_member(std::string_view text)
    ensures (result)
{
    if (false) {
        return text.find('a') == 0;
    }
    return true;
}

struct Traits : std::char_traits<char> {};

verified bool custom(std::basic_string_view<char, Traits> v)
    ensures (result == result)
{
    return v.empty();
}
