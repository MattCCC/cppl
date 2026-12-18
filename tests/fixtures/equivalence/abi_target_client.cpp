// Independent native client of abi_targets.cpp. No C++L declarations.
#if defined(__x86_64__) && !defined(_WIN32)
#define PACKET_CALL __attribute__((ms_abi))
#else
#define PACKET_CALL
#endif
struct alignas(16) Packet {
    unsigned long stamp;
    unsigned lane;
    unsigned short payload[4];
};
unsigned long stamp(Packet);
unsigned read_lane(const Packet&);
extern "C" unsigned int twice(unsigned int);
unsigned long packet_size();
unsigned long lane_offset();
unsigned long payload_offset();
Packet PACKET_CALL identity(Packet);
unsigned call_lane(unsigned (*)(const Packet&), const Packet&);

int main() {
    for (unsigned i = 0; i != 256; ++i) {
        const Packet original{~0ul - i, i, {0, 7, 31, 65535}};
        const Packet copy = identity(original);
        if (stamp(copy) != ~0ul - i || copy.payload[3] != 65535 || call_lane(read_lane, copy) != i)
            return 1;
        if (twice(~0u - i) != (~0u - i) + (~0u - i))
            return 2;
    }
    return lane_offset() == sizeof(unsigned long) && payload_offset() == sizeof(unsigned long) + sizeof(unsigned) &&
                   packet_size() == sizeof(Packet)
               ? 0
               : 3;
}
