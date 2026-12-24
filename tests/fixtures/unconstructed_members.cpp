// SPEC: CLASS-004, CLASS-011, DEFINEDBEHAVIOR-010
// A call that is the whole of a mem-initializer may write a member declared,
// and so constructed, before the one it initializes (C++ [class.base.init]).
verified unsigned advance(unsigned& value)
    expects (value <= 100u)
    ensures (value == old(value) + 1u && result == old(value))
{
    const unsigned held = value;
    value = held + 1u;
    return held;
}

struct Ticket {
    unsigned next;
    unsigned number;

    verified explicit Ticket(unsigned from)
        expects (from <= 100u)
        ensures (next == from + 1u && number == from)
        : next(from), number(advance(next))
    {}
};

int main() {
    const Ticket ticket(7u);
    return ticket.next == 8u && ticket.number == 7u ? 0 : 1;
}
