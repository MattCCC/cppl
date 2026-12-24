// SPEC: CXX-001, CXX-002, WORD-008, WORD-009, TEMPLATE-001, ABI-001
#ifndef CPPL_STANDARD_MODES_API_HPP
#define CPPL_STANDARD_MODES_API_HPP

#if __cplusplus != EXPECT_MODE
#error The compiler selected the wrong source standard
#endif

// Contextual words in a macro, a type, a member, a template and an
// overload set. The callback and returned aggregate cross the native ABI.
#define MODE_MEMBER(name) unsigned name
namespace mode {
struct proof {
    MODE_MEMBER(verified);
    unsigned width;
};
template <class T> struct law {
    static unsigned read(const T& packet) {
        return packet.verified;
    }
};
inline unsigned read(const proof& packet) {
    return law<proof>::read(packet);
}
inline unsigned read(unsigned n) {
    return n + 1u;
}
typedef unsigned (*callback)(unsigned);
proof relay(proof packet, callback transform);
} // namespace mode
#undef MODE_MEMBER

unsigned preserve(unsigned value);
#endif
