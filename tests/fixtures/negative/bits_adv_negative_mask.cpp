// SPEC: ARITH-005, CONSTRUCT-035
// A mask reads the two's-complement bits, so the low byte of a negative value
// is not its remainder: -1 & 0xFF is 255, and -1 % 256 is -1.
verified int low_byte(int x)
    ensures (result == x % 256)
{
    return x & 0xFF;
}
