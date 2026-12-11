// An unsafe block in a constructor or a member function, attacked (SPEC.md
// UNSAFE-003, UNSAFE-005, CONTRACT-011, REFINEOBL-002; TRUST.md TCB-UNSAFE-002,
// TCB-UNSAFE-003, TCB-OBJ-011). The block may write any member of the object:
// one a mem-initializer set, one whose type is refined, and the block's own
// `return` leaves a constructor before it assigns a member it owes. Each claim
// resting on the member must be refused, and so must each caller's. The
// accepted counterparts are in `unsafe_exits_adversarial.cpp`.
unsigned samples = 0u;

unsafe unsigned sample() noexcept {
    ++samples;
    return samples % 2u;
}

type Positive = unsigned where (self > 0u);

struct Made {
    unsigned a;

    verified Made(unsigned x)
        ensures (a == x) : a(x) {
        unsafe {
            a = x + 1u;
        }
    }
};

verified unsigned built(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    const Made m(x);
    return m.a;
}

struct Holder {
    Positive p;

    verified void poke()
        ensures (p > 0u)
    {
        unsafe {
            p = 0u;
        }
    }

    verified unsigned leave(unsigned x)
        ensures (result == 0u)
    {
        unsafe {
            p = 0u;
            if (sample() == 1u) {
                return 0u;
            }
        }
        return 0u;
    }
};

verified unsigned poked(unsigned x)
    ensures (result > 0u)
{
    Holder h{5u};
    h.poke();
    return h.p;
}

struct Partial {
    unsigned a;
    unsigned b;

    verified Partial(unsigned x)
        ensures (a == x && b == 1u) : a(x) {
        unsafe {
            if (sample() == 1u) {
                return;
            }
        }
        b = 1u;
    }
};

verified unsigned partial(unsigned x)
    ensures (result == 1u)
{
    const Partial q(x);
    return q.b;
}
