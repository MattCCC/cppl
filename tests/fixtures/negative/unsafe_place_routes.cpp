// SPEC: UNSAFE-003, UNSAFE-005, TCB-UNSAFE-004
//
// An unsafe block may change a parameter this body does not track by naming it
// through a cast, a choice, a range `for`, a structured binding or a `const`
// binding whose `const` it casts away, and by handing it to code no signature
// confines. Each claim below is false after its block, and must not be proven.
// The `float` member, or the private one, is what leaves `s` untracked.
struct Gap {
    float weight;
    unsigned a;
    unsigned b[2];
};

struct Tagged {
    unsigned tag;
    Tagged(unsigned given, unsigned kept) : tag(given), hidden(kept) {}

  private:
    unsigned hidden;
};

struct Wide : Tagged {
    unsigned extra;
    Wide(unsigned given, unsigned more) : Tagged(given, more), extra(more) {}
};

verified void poke(const Tagged& tagged)
    ensures (true)
{
    unsafe {
        const_cast<Tagged&>(tagged).tag = 5u;
    }
}

void store(Tagged& tagged) {
    tagged.tag = 5u;
}

verified unsigned through_const_cast(Tagged s)
    ensures (result == s.tag)
{
    unsafe {
        const_cast<Tagged&>(s).tag = 5u;
    }
    return s.tag;
}

verified unsigned through_base(Wide s)
    ensures (result == s.tag)
{
    unsafe {
        static_cast<Tagged&>(s).tag = 5u;
    }
    return s.tag;
}

verified unsigned through_choice(Tagged s, Tagged t, bool first)
    ensures (result == s.tag)
{
    unsafe {
        (first ? s : t).tag = 5u;
    }
    return s.tag;
}

verified unsigned through_range(Gap s)
    ensures (result == s.a)
{
    unsafe {
        for (unsigned& element : s.b) {
            element = 5u;
        }
    }
    return s.a;
}

verified unsigned through_binding(Gap s)
    ensures (result == s.a)
{
    unsafe {
        auto& [weight, a, b] = s;
        a = 5u;
    }
    return s.a;
}

verified unsigned through_const_binding(Tagged s)
    ensures (result == s.tag)
{
    unsafe {
        const Tagged& seen = s;
        const_cast<Tagged&>(seen).tag = 5u;
    }
    return s.tag;
}

verified unsigned through_const_argument(Tagged s)
    ensures (result == s.tag)
{
    unsafe {
        poke(s);
    }
    return s.tag;
}

verified unsigned through_pointer_to_function(Tagged s)
    ensures (result == s.tag)
{
    unsafe {
        void (*const run)(Tagged&) = store;
        run(s);
    }
    return s.tag;
}

int main() {
    return static_cast<int>(through_const_argument(Tagged{1u, 2u}));
}
