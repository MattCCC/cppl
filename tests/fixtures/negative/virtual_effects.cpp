// SPEC: CONTRACT-015, CLASS-018, CLASS-021, TERMINATION-006, INTERACT-036
// What an override writes and the measure it states are compared with those of
// the function it overrides (SPEC.md CLASS-021). `Widened` writes a member its
// base does not have, `Recorded` a mutable one, `Longer` states a measure of
// another length, `Raised` one that is larger and `Unmeasured` none, so each is
// refused where it is declared. `bumped` and `settled` claim of a dispatched
// call what its contract does not say, and `stuck` recurses at the measure it
// was entered with. ExtendedRead asks for two objects through a pointer
// for which the base contract supplies just one.
namespace {

struct Counter {
    unsigned count = 0u;

    virtual verified void bump()
        ensures (count == old(count))
    {
    }
};

struct Widened final : Counter {
    unsigned other = 0u;

    verified void bump() override
        ensures (count == old(count))
    {
        other = 1u;
    }
};

struct Cached {
    mutable unsigned cache = 0u;

    virtual verified unsigned get() const
        ensures (result == 1u)
    {
        return 1u;
    }
};

struct Recorded final : Cached {
    mutable unsigned calls = 0u;

    verified unsigned get() const override
        ensures (result == 1u)
    {
        calls = 1u;
        return 1u;
    }
};

struct Measured {
    virtual ~Measured() = default;

    virtual verified unsigned down(unsigned n) const
        expects (n < 100u)
        ensures (result == 0u)
        decreases (n)
    {
        return 0u;
    }
};

struct Longer final : Measured {
    verified unsigned down(unsigned n) const override
        expects (n < 100u)
        ensures (result == 0u)
        decreases (n, n)
    {
        return 0u;
    }
};

struct Raised final : Measured {
    verified unsigned down(unsigned n) const override
        expects (n < 100u)
        ensures (result == 0u)
        decreases (n + 1u)
    {
        return 0u;
    }
};

struct Reader {
    virtual ~Reader() = default;

    virtual verified unsigned read(const unsigned* p) const
        expects (readable(p))
        ensures (result == 0u)
    {
        return 0u;
    }
};

struct Tally {
    unsigned count = 0u;

    virtual verified void bump()
        expects (count < 100u)
        ensures (count <= old(count) + 1u)
    {
        count = count + 1u;
    }
};

verified void bumped(Tally& tally)
    expects (tally.count < 100u)
    ensures (tally.count == old(tally.count) + 1u)
{
    tally.bump();
}

struct Stuck {
    virtual verified unsigned stuck(unsigned n) const
        ensures (result == 0u)
        decreases (n)
    {
        return n == 0u ? 0u : stuck(n);
    }
};

// Nothing compares a measure the override does not state.
struct Unmeasured final : Measured {
    verified unsigned down(unsigned n) const override
        expects (n < 100u)
        ensures (result == 0u)
    {
        return 0u;
    }
};

// A member the overridden function may write, though its body does not: the
// override may write it, and a dispatched call leaves it unknown.
struct Level {
    unsigned height = 0u;

    virtual verified void settle()
        ensures (true)
    {
    }
};

struct Sinking final : Level {
    verified void settle() override
        ensures (height == 0u)
    {
        height = 0u;
    }
};

verified void settled(Level& level)
    ensures (level.height == old(level.height))
{
    level.settle();
}

} // namespace

// A caller through Reader supplies a single object, never a second.
struct ExtendedRead final : Reader {
    verified unsigned read(const unsigned* p) const override
        expects (readable(p, 2u))
        ensures (result == 0u)
    {
        return 0u;
    }
};

int main() {
    return 0;
}
