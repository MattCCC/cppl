// SPEC: STDMODEL-003, STDOBL-022, STDOBL-023, CONSTRUCT-044
#include <array>
#include <cstdio>
#include <optional>
#include <tuple>
#include <utility>

verified bool first_decides()
    ensures (result)
{
    const std::pair<unsigned, unsigned> a(1u, 9u);
    const std::pair<unsigned, unsigned> b(2u, 0u);
    return a < b;
}

verified bool later_decides()
    ensures (result)
{
    const std::tuple<int, bool, int> a(-1, false, 3);
    const std::tuple<int, bool, int> b(-1, false, -4);
    return a > b;
}

verified bool equal_arrays()
    ensures (result)
{
    const std::array<int, 2> a{1, 2};
    const std::array<int, 2> b{1, 2};
    return a <= b && b >= a;
}

verified bool empty_first()
    ensures (result)
{
    const std::optional<unsigned> a;
    const std::optional<unsigned> b = 0u;
    return a < b;
}

verified bool payload_order()
    ensures (!result)
{
    const std::optional<unsigned> a = 1u;
    const std::optional<unsigned> b = 2u;
    return a >= b;
}

verified bool zero_first()
    ensures (result)
{
    const std::pair<int, int> a(1, 0);
    const std::pair<int, int> b(1, 1);
#if __cplusplus >= 202002L
    return 0 > (a <=> b);
#else
    return b > a;
#endif
}

int main() {
    if (!zero_first())
        return 1;
    std::printf("%d %d %d %d %d\n", first_decides(), later_decides(), equal_arrays(), empty_first(), payload_order());
}
