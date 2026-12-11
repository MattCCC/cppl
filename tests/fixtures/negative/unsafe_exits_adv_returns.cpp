// A value an unsafe block returns, attacked (SPEC.md UNSAFE-005, C.11;
// TRUST.md TCB-UNSAFE-003). It is unknown within the function's result type,
// and that type holds more than the claims below admit: an enumeration
// without a fixed underlying type holds every value of its narrowest bit-field,
// one with a fixed type every value of that type, a `bool` either value, and a
// record each member's. Each claim fails on the block's return and must be
// refused there. The accepted counterparts are in `unsafe_exits_adversarial.cpp`.
unsigned samples = 0u;

unsafe unsigned sample() noexcept {
    ++samples;
    return samples % 2u;
}

enum Plain { a, b, c };
enum class Scoped : unsigned char { low, mid, high };

// 3 is a value of Plain.
verified Plain plain(unsigned x)
    ensures (result == a || result == b || result == c)
{
    unsafe {
        if (sample() == 1u) {
            return static_cast<Plain>(3);
        }
    }
    return a;
}

// 200 is a value of Scoped.
verified Scoped scoped(unsigned x)
    ensures (result == Scoped::low || result == Scoped::mid || result == Scoped::high)
{
    unsafe {
        if (sample() == 1u) {
            return static_cast<Scoped>(200);
        }
    }
    return Scoped::low;
}

// The block may return true.
verified bool falsehood(unsigned x)
    ensures (!result)
{
    unsafe {
        if (sample() == 1u) {
            return true;
        }
    }
    return false;
}

struct Mixed {
    unsigned low : 3;
    bool flag;
    Plain kind;
};

// A member of enumeration type is unknown within its type, member by member.
verified Mixed kinds(unsigned x)
    ensures (result.kind == a || result.kind == b || result.kind == c)
{
    unsafe {
        if (sample() == 1u) {
            Mixed m{0u, false, a};
            m.kind = static_cast<Plain>(3);
            return m;
        }
    }
    return Mixed{0u, false, a};
}

// A signed result may be negative.
verified int signed_result(int x)
    ensures (result >= 0)
{
    unsafe {
        if (sample() == 1u) {
            return -7;
        }
    }
    return 0;
}
