// SPEC: STDMODEL-011, STDMODEL-012, STDMODEL-015, STDMODEL-016, STDMODEL-028, STDMODEL-030
#include <array>
#include <span>
#include <string>
#include <string_view>
#include <vector>

verified unsigned no_last(const std::vector<unsigned>& v)
    ensures (result == result)
{
    return v.back();
}

verified char no_first(const std::string& s)
    ensures (result == result)
{
    return s.front();
}

verified unsigned no_element()
    ensures (result == result)
{
    const std::array<unsigned, 0> a{};
    return a.back();
}

verified unsigned stale()
    ensures (result == 1u)
{
    std::vector<unsigned> v{1u};
    const unsigned& first = v.front();
    v.push_back(5u);
    return first;
}

verified unsigned one_element()
    ensures (result == 1u)
{
    std::vector<unsigned> v{1u};
    v.back() = 5u;
    return v.front();
}

verified unsigned changed_array()
    ensures (result == 2u)
{
    std::array<unsigned, 2> a{1u, 2u};
    a.back() = 7u;
    return a[1];
}

verified char nonzero(const std::string& s)
    ensures (result != '\0')
{
    return s[s.size()];
}

verified char beyond(const std::string& s)
    ensures (result == result)
{
    return s[s.size() + 1u];
}

verified char other(const std::string& a, const std::string& b)
    ensures (result == '\0')
{
    return a[b.size()];
}

verified char view_end(std::string_view s)
    expects (readable(s))
    ensures (result == result)
{
    return s[s.size()];
}

verified void overwrite(std::string s)
    ensures (true)
{
    s[s.size()] = 'x';
}

verified char by_reference(const std::string& s)
    ensures (result == '\0')
{
    const char& end = s[s.size()];
    return end;
}

verified char uninitialized(std::string_view s)
    expects (valid_range(s) && !s.empty())
    ensures (result == result)
{
    return s.back();
}

verified void missing_write(std::span<unsigned> s)
    expects (readable(s) && !s.empty())
    ensures (true)
{
    s.front() = 7u;
}

verified unsigned empty_span(std::span<const unsigned> s)
    expects (readable(s))
    ensures (result == result)
{
    return s.back();
}
