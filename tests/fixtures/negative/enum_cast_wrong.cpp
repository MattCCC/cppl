// SPEC: ARITH-008
// A cast claimed to keep a value the unsigned underlying type reduces: twin of
// reduced. 257 is 1 modulo 256.
enum class Light : unsigned char { off = 0, dim = 1, on = 2 };

verified Light reduced(unsigned code)
    expects (code == 257u)
    ensures (static_cast<unsigned char>(result) == 2)
{
    return static_cast<Light>(code);
}
