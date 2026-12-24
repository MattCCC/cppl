#include "api.hpp"

#ifdef CHECK_CONTRACT
#if __cplusplus < 201103L
proof nullptr(unsigned x)
    proves (x == x)
{
    refl;
}
#elif __cplusplus < 202002L
proof concept(unsigned x)
    proves (x == x)
{
    refl;
}
#else
proof reflexive(unsigned x)
    proves (x == x)
{
    refl;
}
#endif
verified unsigned preserve(unsigned value) ensures(result == value)
#else
unsigned preserve(unsigned value)
#endif
{
#ifdef WRONG_RESULT
    return value + 1u;
#else
    return value;
#endif
}

mode::proof mode::relay(proof packet, callback transform) {
    if (!transform)
        throw read(packet);
    packet.verified = transform(preserve(read(packet)));
    return packet;
}
