// SPEC: STDMODEL-010, STDMODEL-011, STDOBL-014
#include <array>

using Empty = std::array<unsigned, 0>;

verified unsigned impossible(Empty a)
    ensures (true)
{
    return a[0];
}

verified bool wrong()
    ensures (!result)
{
    Empty a{};
    return a.empty();
}

struct Unmodeled {};
verified bool unsupported()
    ensures (result)
{
    std::array<Unmodeled, 0> a{};
    return a.empty();
}

Empty external();
verified bool skipped()
    ensures (result)
{
    Empty a = external();
    return a.empty();
}

int main() {
    return 0;
}
