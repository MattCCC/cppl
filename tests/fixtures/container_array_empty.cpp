// SPEC: STDMODEL-010, STDMODEL-011, STDMODEL-018, STDOBL-014
#include <array>

using Empty = std::array<unsigned, 0>;

verified bool equal_empty(Empty a)
    ensures (result)
{
    Empty b;
    Empty c = a;
    return a.empty() && b.size() == 0u && c == b;
}

verified bool different()
    ensures (!result)
{
    Empty a{};
    Empty b{};
    return a != b;
}

verified bool local_empty()
    ensures (result)
{
    Empty local{};
    return local.empty() && local.size() == 0u && equal_empty(local);
}

int main() {
    return local_empty() && equal_empty(Empty{}) && !different() ? 0 : 1;
}
