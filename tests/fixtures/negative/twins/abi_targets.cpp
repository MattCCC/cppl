// SPEC: ABI-001, ABI-002, ABI-005, ERASE-010, ERASE-011, ERASE-018.
type Lane = unsigned where (self < 256u);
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
law same(unsigned long x)
    proves (x + 0ul == x);
verified unsigned long stamp(Packet p)
    ensures (result == p.stamp)
{
    return p.stamp;
}
verified unsigned read_lane(const Packet& p)
    ensures (result == p.lane)
{
    return p.lane;
}
extern "C" {
verified unsigned int twice(unsigned int n)
    ensures (result == n + n)
{
    ghost unsigned int before = n;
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
verified Packet PACKET_CALL identity(Packet item)
    ensures (result.lane != item.lane)
{
    return item;
}
unsigned call_lane(unsigned (*cb)(const Packet&), const Packet& p) {
    return cb(p);
}
