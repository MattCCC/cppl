// SPEC: CONTRACT-015, CLASS-018, TERMINATION-006, INTERACT-036
// What an override writes, which storage it requires and whether it
// terminates are not compared with the function it overrides, so a virtual
// function whose contract would need them compared is refused: one that may
// write its object, one whose object has a mutable member, one that states a
// measure and one that states a memory capability.
namespace {

struct Counter {
    virtual ~Counter() = default;
    unsigned count = 0u;

    virtual verified void bump()
        ensures (count == count)
    {
        count = count;
    }
};

struct Cached {
    virtual ~Cached() = default;
    mutable unsigned cache = 0u;

    virtual verified unsigned get() const
        ensures (result == 1u)
    {
        return 1u;
    }
};

struct Measured {
    virtual ~Measured() = default;

    virtual verified unsigned down(unsigned n) const
        ensures (result == 0u)
        decreases (n)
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

} // namespace

int main() {
    return 0;
}
