// SPEC: STDMODEL-011, STDMODEL-012, STDMODEL-015, STDMODEL-016, STDMODEL-028, STDMODEL-030
#include <array>
#include <span>
#include <string>
#include <string_view>
#include <vector>

verified unsigned inserted()
    ensures (result == 12u)
{
    std::vector<unsigned> v;
    v.push_back(4u);
    v.push_back(12u);
    return v.back();
}

verified unsigned wrote()
    ensures (result == 7u)
{
    std::vector<unsigned> v{2u, 3u};
    v.front() = 7u;
    return v[0];
}

verified unsigned alias()
    ensures (result == 9u)
{
    std::vector<unsigned> v{1u};
    unsigned& first = v.front();
    first = 9u;
    return v.back();
}

verified bool same_last(const std::vector<unsigned>& v)
    expects (!v.empty())
    ensures (result)
{
    return v.back() == v[v.size() - 1u];
}

verified unsigned fixed_array()
    ensures (result == 8u)
{
    std::array<unsigned, 2> a{1u, 2u};
    a.back() = 7u;
    return a.front() + a[1];
}

verified char first_character(const std::string& s)
    expects (!s.empty())
    ensures (result == result)
{
    return s.front();
}

verified char terminator(const std::string& s)
    ensures (result == '\0')
{
    return s[s.size()];
}

verified char changed()
    ensures (result == '\0')
{
    std::string s;
    s.push_back('x');
    return s[s.length()];
}

verified char borrowed(std::string_view s)
    expects (readable(s) && !s.empty())
    ensures (result == result)
{
    return s.back();
}

verified unsigned first_element(std::span<const unsigned> s)
    expects (readable(s) && !s.empty())
    ensures (result == result)
{
    return s.front();
}

verified void set_last(std::span<unsigned> s)
    expects (writable(s) && !s.empty())
    ensures (true)
{
    s.back() = 42u;
}

int main() {
    unsigned a[]{4u, 3u};
    set_last(a);
    return inserted() != 12 || wrote() != 7 || alias() != 9 || !same_last({5, 6}) ||
           fixed_array() != 8 || first_character("x") != 'x' || terminator("") != 0 ||
           terminator("abc") != 0 || changed() != 0 || borrowed("ab") != 'b' ||
           first_element(a) != 4 || a[1] != 42;
}
