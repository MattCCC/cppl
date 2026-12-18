// SPEC: STDMODEL-011, STDOBL-043, COVERAGE-095, COVERAGE-096, ERASE-003
#include <algorithm>
#include <array>
#include <cstddef>
#include <iterator>

using Values = std::array<int, 3>;

verified std::ptrdiff_t occurrences(Values a, int needle)
    ensures (result == std::count(a.begin(), a.end(), needle))
{
    return std::count(a.cbegin(), a.cend(), needle);
}

verified bool ordered()
    ensures (result)
{
    Values a{1, 2, 2};
    std::array<int, 4> b{1, 2, 2, 4};
    bool prefix = std::equal(a.begin(), a.end(), b.begin());
    bool different = !std::equal(a.begin(), a.end(), b.begin(), b.end());
    bool before = std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end());
    bool sorted = std::is_sorted(std::begin(a), std::end(a));
    a[1] = 4;
    return prefix && different && before && sorted && !std::is_sorted(a.begin(), a.end()) &&
           std::count(a.begin(), a.end(), 2) == 1;
}

verified bool empty_ranges()
    ensures (result)
{
    std::array<int, 0> a{};
    std::array<int, 0> b{};
    return std::is_sorted(a.begin(), a.end()) && std::equal(a.begin(), a.end(), b.begin(), b.end()) &&
           std::count(a.begin(), a.end(), 0) == 0;
}

#if __cplusplus >= 202002L
verified bool ranges()
    ensures (result)
{
    Values a{1, 2, 2};
    Values b{1, 3, 2};
    return std::ranges::count(a, 2) == 2 && std::ranges::is_sorted(a) && !std::ranges::equal(a, b) &&
           std::ranges::lexicographical_compare(a, b);
}
#endif

#if defined(__cpp_lib_ranges_contains) && defined(__cpp_lib_ranges_starts_ends_with)
verified bool subranges()
    ensures (result)
{
    Values a{1, 2, 3};
    std::array<int, 2> b{2, 3};
    return std::ranges::contains(a, 3) && std::ranges::ends_with(a, b) && !std::ranges::starts_with(a, b) &&
           !std::ranges::ends_with(b, a);
}
#endif

int main() {
#if __cplusplus >= 202002L
    if (!ranges())
        return 1;
#endif
#if defined(__cpp_lib_ranges_contains) && defined(__cpp_lib_ranges_starts_ends_with)
    if (!subranges())
        return 2;
#endif
    return occurrences({2, 3, 2}, 2) == 2 && ordered() && empty_ranges() ? 0 : 3;
}
