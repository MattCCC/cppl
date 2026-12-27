// SPEC: STDMODEL-001, STDOBL-043, VERIFIED-031, VERIFIED-033
#include <utility>

verified unsigned not_new() ensures (result == 8u) {
    unsigned x = 3u;
    return std::exchange(x, 8u);
}
verified unsigned not_old() ensures (result == 3u) {
    unsigned x = 3u;
    std::exchange(x, 8u);
    return x;
}
verified int not_first() ensures (result == 3) {
    int x = 3;
    int y = 8;
    std::swap(x, y);
    return x;
}
verified int not_second() ensures (result == 8) {
    int x = 3;
    int y = 8;
    std::swap(x, y);
    return y;
}
verified unsigned uninitialized_swap() ensures (true) {
    unsigned x;
    unsigned y = 8u;
    std::swap(x, y);
    return x;
}
verified unsigned uninitialized_exchange() ensures (true) {
    unsigned x;
    return std::exchange(x, 8u);
}
verified unsigned possible_alias(unsigned& a, const unsigned& b)
    expects (b == 3u)
    ensures (result == 3u)
{
    std::exchange(a, 8u);
    return b;
}
namespace other {
void swap(unsigned&, unsigned&) {}
}
verified unsigned different_declaration() ensures (result == 8u) {
    unsigned x = 3u;
    unsigned y = 8u;
    other::swap(x, y);
    return x;
}
type Small = unsigned where (self < 6u);
verified unsigned invalid_store() ensures (true) {
    Small x = 1u;
    std::exchange(x, 8u);
    return x;
}
verified unsigned invalid_swap() ensures (true) {
    Small x = 1u;
    unsigned y = 8u;
    std::swap(x, y);
    return x;
}
verified unsigned cross_type() ensures (result == 3u) {
    unsigned local = 3u;
    return std::exchange(local, 5);
}
verified unsigned assumed_old() ensures (result == 3u) {
    unsigned x = 3u;
    unsigned y;
    std::exchange(x, y);
    return x;
}
