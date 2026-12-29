// SPEC: STDMODEL-001, STDOBL-043, VERIFIED-031, ERASE-003
#include <utility>

verified unsigned before_exchange()
    ensures (result == 3u)
{
    unsigned local = 3u;
    return std::exchange(local, 8u);
}
verified unsigned after_exchange()
    ensures (result == 8u)
{
    unsigned local = 3u;
    std::exchange(local, 8u);
    return local;
}
verified int read_both()
    ensures (result == 1)
{
    int a = 1;
    int b = 8;
    std::swap(a, b);
    return a == 8 && b == 1 ? 1 : 0;
}
verified unsigned swap_self(unsigned x)
    ensures (result == x)
{
    unsigned local = x;
    std::swap(local, local);
    return local;
}
verified unsigned exchange_self(unsigned x)
    ensures (result == x)
{
    unsigned local = x;
    return std::exchange(local, local);
}
verified unsigned saved_value(unsigned n)
    ensures (result == n)
{
    unsigned x = n;
    unsigned y = 7u;
    unsigned saved = std::exchange(x, y);
    y = 9u;
    return x == 7u ? saved : 0u;
}
verified unsigned replace(unsigned& x)
    ensures (x == 8u && result == old(x))
{
    return std::exchange(x, 8u);
}
int main() {
    unsigned local = 2u;
    return before_exchange() == 3u && after_exchange() == 8u && read_both() == 1 && swap_self(6u) == 6u &&
                   exchange_self(4u) == 4u && saved_value(3u) == 3u && replace(local) == 2u && local == 8u
               ? 0
               : 1;
}
