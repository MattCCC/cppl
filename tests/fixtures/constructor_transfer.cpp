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

verified unsigned clone_ticket(unsigned x)
    expects (x < 20u)
    ensures (result == x + 1u)
{
    const Ticket from(x);
    const Ticket to = from;
    return to.code + to.stamp;
}

verified unsigned transfer_ticket(unsigned x)
    expects (x < 20u)
    ensures (result == x + 8u)
{
    Ticket from(x);
    const unsigned& alias = from.stamp;
    const Ticket to(static_cast<Ticket&&>(from));
    return to.code + to.stamp + from.code + alias;
}

int main() {
    return clone_ticket(6u) == 7u && transfer_ticket(6u) == 14u ? 0 : 1;
}
