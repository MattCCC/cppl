// SPEC: STORAGE-007, STORAGE-008, CLASS-004, CONTRACT-011
struct Ticket {
    unsigned code;
    unsigned stamp;

    verified explicit Ticket(unsigned x)
        ensures (code == x && stamp == 1u)
        : code(x), stamp(1u) {}

    verified Ticket(const Ticket& source)
        expects (source.code < 20u)
        ensures (code == source.code + 1u && stamp == 0u)
        : code(source.code + 1u), stamp(0u) {}

    verified Ticket(Ticket&& source)
        expects (source.code < 20u)
        ensures (code == old(source.code) && stamp == old(source.stamp) &&
                 source.code == 0u && source.stamp == 7u)
        : code(source.code), stamp(source.stamp) {
        source.code = 0u;
        source.stamp = 7u;
    }
};

verified unsigned unchanged_copy()
    ensures (result == 6u)
{
    const Ticket from(6u);
    const Ticket to = from;
    return to.code;
}

verified unsigned stale_move()
    ensures (result == 1u)
{
    Ticket from(6u);
    const unsigned& alias = from.stamp;
    const Ticket to(static_cast<Ticket&&>(from));
    return alias;
}

verified unsigned bad_copy()
    ensures (result == 21u)
{
    const Ticket from(20u);
    const Ticket to(from);
    return to.code;
}

verified unsigned bad_move()
    ensures (result == 20u)
{
    Ticket from(20u);
    const Ticket to(static_cast<Ticket&&>(from));
    return to.code;
}

verified unsigned shared(Ticket& from)
    ensures (result == 0u)
{
    const Ticket to(static_cast<Ticket&&>(from));
    return from.code;
}

verified unsigned self_copy()
    ensures (result == 1u)
{
    const Ticket to(to);
    return to.code;
}

struct Narrow {
    unsigned code;
    unsigned stamp;
    verified explicit Narrow(unsigned x)
        ensures (code == x)
        : code(x) {}
    verified Narrow(const Narrow& source)
        ensures (code == source.code && stamp == source.stamp)
        : code(source.code), stamp(source.stamp) {}
};

verified unsigned partial()
    ensures (result == 0u)
{
    const Narrow from(5u);
    const Narrow to(from);
    return to.stamp;
}

struct Throws {
    unsigned slot;
    verified explicit Throws(unsigned x)
        ensures (slot == x)
        : slot(x) {}
    verified Throws(Throws&& source)
        ensures (slot == old(source.slot) && source.slot == 0u)
        : slot(source.slot) {
        source.slot = 0u;
        if (slot != 0u)
            throw 1;
    }
};

verified unsigned interrupted()
    ensures (result == 6u)
{
    Throws from(6u);
    try {
        const Throws to(static_cast<Throws&&>(from));
        return to.slot;
    } catch (...) {
        return from.slot;
    }
}

verified unsigned stale_iteration()
    ensures (result == 6u)
{
    Ticket from(6u);
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u && from.code == 6u)
    {
        const Ticket to(static_cast<Ticket&&>(from));
        ++i;
    }
    return from.code;
}

struct Wrong {
    unsigned x;
    verified Wrong(const Wrong& source)
        ensures (x == source.x)
        : x(0u) {}
};

struct Mutable {
    mutable unsigned x;
    verified Mutable(const Mutable& source)
        ensures (x == 0u)
        : x(0u) {
        source.x = 1u;
    }
};

struct BadSource {
    unsigned x;
    verified BadSource(BadSource& source)
        ensures (x == source.x)
        : x(source.x) {}
};

verified unsigned temporary()
    ensures (result == 0u)
{
    Ticket from(6u);
    const Ticket to(static_cast<Ticket&&>(Ticket(from)));
    return from.code;
}

type Active = Ticket where (self.code > 0u);

verified unsigned inactive()
    ensures (result == 0u)
{
    Active from(6u);
    const Ticket to(static_cast<Ticket&&>(from));
    return from.code;
}

verified unsigned taken()
    ensures (result == 0u)
{
    Ticket from(6u);
    const Ticket to(static_cast<Ticket&&>(from));
    return *(&from.code);
}

verified unsigned misread()
    ensures (result == 1u)
{
    Ticket from(6u);
    const Ticket to(static_cast<Ticket&&>(from));
    return from.stamp;
}

int main() { return 0; }
