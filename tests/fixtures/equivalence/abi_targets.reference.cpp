// Ordinary C++ for the interface in abi_targets.cpp, written by hand.
using Lane = unsigned;
#if defined(__x86_64__) && !defined(_WIN32)
#define PACKET_CALL __attribute__((ms_abi))
#else
#define PACKET_CALL
#endif
struct alignas(16) Packet {
    unsigned long stamp;
    Lane lane;
    unsigned short payload[4];
};
unsigned long stamp(Packet p) {
    return p.stamp;
}
unsigned read_lane(const Packet& p) {
    return p.lane;
}
extern "C" {
unsigned int twice(unsigned int n) {
    return n + n;
}
}
unsigned long packet_size() {
    return sizeof(Packet);
}
unsigned long lane_offset() {
    return __builtin_offsetof(Packet, lane);
}
unsigned long payload_offset() {
    return __builtin_offsetof(Packet, payload);
}
Packet PACKET_CALL identity(Packet item) {
    return item;
}
unsigned call_lane(unsigned (*cb)(const Packet&), const Packet& p) {
    return cb(p);
}
