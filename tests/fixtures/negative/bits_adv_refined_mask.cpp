// SPEC: ARITH-005, CONSTRUCT-035
// A mask one bit too wide does not make a low byte.
type LowByte = unsigned where ((self & 0xFFFFFF00u) == 0u);

verified LowByte low_refined(unsigned x) {
    return x & 0x1FFu;
}
