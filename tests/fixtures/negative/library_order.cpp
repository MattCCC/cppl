// SPEC: STDMODEL-003, STDOBL-022, STDOBL-023, CONSTRUCT-044
#include <optional>
#include <tuple>
#include <utility>

verified bool wrong_first()
    ensures (!result)
{
    const std::pair<int, int> a(-1, 9);
    const std::pair<int, int> b(2, 0);
    return a < b;
}

verified bool wrong_later()
    ensures (result)
{
    const std::tuple<int, int> a(2, 9);
    const std::tuple<int, int> b(2, 0);
    return a <= b;
}

verified bool wrong_engagement()
    ensures (result)
{
    const std::optional<unsigned> a;
    const std::optional<unsigned> b = 0u;
    return b < a;
}

verified bool wrong_both_empty()
    ensures (result)
{
    const std::optional<unsigned> a;
    const std::optional<unsigned> b;
    return a < b;
}

enum class Key : unsigned { first, second };
bool operator<(Key, Key) {
    return false;
}

verified bool custom_order(std::pair<Key, int> a, std::pair<Key, int> b)
    ensures (result == result)
{
    return a < b;
}
