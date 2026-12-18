// SPEC: STDMODEL-011, STDOBL-043, COVERAGE-095, COVERAGE-096
#include <algorithm>
#include <array>
#include <functional>

using Values = std::array<int, 3>;

verified bool mixed_range(Values a, Values b)
    ensures (result)
{
    return std::is_sorted(a.begin(), b.end());
}

verified bool short_range(Values a)
    ensures (result)
{
    std::array<int, 2> b{};
    return std::equal(a.begin(), a.end(), b.begin());
}

verified bool custom_order(Values a)
    ensures (result)
{
    return std::ranges::is_sorted(a, std::greater<int>{});
}

verified bool stale_count()
    ensures (result)
{
    Values a{1, 2, 2};
    a[1] = 4;
    return std::count(a.begin(), a.end(), 2) == 2;
}

verified bool longer_prefix()
    ensures (result)
{
    Values a{1, 2, 2};
    std::array<int, 2> b{1, 2};
    return std::ranges::lexicographical_compare(a, b);
}
