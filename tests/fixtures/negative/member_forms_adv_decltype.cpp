// SPEC: CONSTRUCT-056, ARITH-006
// Trailing return types written as `decltype`, attacked (SPEC.md
// CONSTRUCT-056, ARITH-006). In a unit that declares no refinement,
// `decltype` of a promoted product and of a promoted sum of a member and a
// parameter, and of a sum of two parameters, is `int`, as C++ gives it: the
// product of two 16-bit values overflows `int`, and each sum is claimed to
// stay within 65535, which the promotion does not keep. Each is refused. With
// a refinement declared, the same spelling is refused by name
// (`member_forms_adv_refined.cpp`); `member_forms_adversarial.cpp` writes the
// type out.

struct Box {
    unsigned short v;

    verified auto product(unsigned short w) const -> decltype(v * w)
        ensures (result >= 0)
    {
        return v * w;
    }

    verified auto sum(unsigned short w) const noexcept -> decltype(v + w)
        ensures (result <= 65535)
    {
        return v + w;
    }
};

verified auto add(unsigned short a, unsigned short b) -> decltype(a + b)
    ensures (result <= 65535)
{
    return a + b;
}
