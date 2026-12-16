// SPEC: CLASS-004, CLASS-011, DEFINEDBEHAVIOR-010
// `number` is declared first, so its initializer runs while no object lives
// in `next` yet: the write the call makes there is undefined.
verified unsigned advance(unsigned& value)
    expects (value <= 100u)
    ensures (value == old(value) + 1u && result == old(value))
{
    const unsigned held = value;
    value = held + 1u;
    return held;
}

struct Ticket {
    unsigned number;
    unsigned next;

    verified explicit Ticket(unsigned from)
        expects (from <= 100u)
        ensures (next == from + 1u && number == from)
        : number(advance(next)), next(from)
    {}
};

int main() {
    const Ticket ticket(7u);
    return ticket.next == 8u ? 0 : 1;
}
