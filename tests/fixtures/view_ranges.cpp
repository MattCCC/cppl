// SPEC: VERIFIED-049, STDMODEL-013, STDMODEL-016, STDMODEL-028, STDMODEL-029
#include <cstddef>
#include <span>
#include <string_view>

using View = std::span<const unsigned>;

verified std::size_t prefix(View s, std::size_t n)
    expects (valid_range(s) && n <= s.size())
    ensures (result == n)
{
    return s.first(n).size();
}

verified std::size_t suffix(View s, std::size_t n)
    expects (valid_range(s))
    expects (n <= s.size())
    ensures (result == s.size() - n)
{
    return s.subspan(n).size();
}

verified std::size_t shortened(std::string_view v, std::size_t n)
    expects (valid_range(v) && n <= v.size())
    ensures (result == old(v.size()) - n)
{
    v.remove_prefix(n);
    return v.size();
}

verified std::size_t twice(std::string_view v)
    expects (valid_range(v) && v.size() >= 2u)
    ensures (result == old(v.size()) - 2u)
{
    v.remove_prefix(1u);
    v.remove_prefix(1u);
    return v.size();
}

verified char next_character(std::string_view v)
    expects (readable(v) && v.size() >= 2u)
    ensures (result == result)
{
    v.remove_prefix(1u);
    return v[0];
}

verified std::size_t forward_range(View v)
    expects (valid_range(v))
    ensures (result == v.size())
{
    return prefix(v, v.size());
}

verified std::size_t from_read(View v)
    expects (readable(v))
    ensures (result == v.size())
{
    return suffix(v, 0u);
}

verified std::size_t from_write(std::span<unsigned> v)
    expects (writable(v))
    ensures (result == v.size())
{
    return prefix(v, v.size());
}

int main() {
    unsigned uninitialized[4];
    unsigned initialized[4]{};
    char raw[4];
    return prefix(uninitialized, 4) != 4 || suffix(uninitialized, 4) != 0 ||
           suffix(uninitialized, 0) != 4 || prefix({}, 0) != 0 || suffix({}, 0) != 0 ||
           shortened({raw, 4}, 4) != 0 || shortened({}, 0) != 0 || twice({raw, 4}) != 2 ||
           next_character("ab") != 'b' || forward_range(uninitialized) != 4 ||
           from_read(initialized) != 4 || from_write(uninitialized) != 4;
}
