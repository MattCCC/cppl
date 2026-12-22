// SPEC: LOOP-001, LOOP-004, STMT-005, STDMODEL-019, STORAGE-005, STORAGE-010, VERIFIED-038, CLASS-015
// The refused twins of `../range_elements.cpp`: the member tested is not the one
// kept, a write through the loop variable reaches the elements and the rows it
// was bound to, a write of a copy reaches none, and a loop variable is declared
// only from an element of its own type, by a copy C++ defines, and reached
// through a pointer only under the capability each access needs.

struct Line {
    unsigned quantity;
    unsigned price;
};

struct Basket {
    Line lines[2];

    verified void empty()
        ensures (lines[1].quantity == old(lines[1].quantity))
    {
        auto& held = lines;
        for (Line& line : held) {
            line.quantity = 0u;
        }
    }
};

struct Order {
    Line lines[2];
    unsigned number;
};

class Counted {
public:
    unsigned held;
    Counted(const Counted& other) : held(other.held + 1u) {}
    explicit Counted(unsigned v) : held(v) {}
};

struct Reading {
    unsigned level;
    operator unsigned() const { return level; }
};

verified unsigned other_member_kept(unsigned limit)
    ensures (result <= limit)
{
    Line lines[2] = {{6u, 5u}, {2u, 7u}};
    unsigned best = 0u;
    for (const Line& line : lines)
        invariant (best <= limit)
    {
        if (line.price <= limit) {
            best = line.quantity;
        }
    }
    return best;
}

verified unsigned element_before(unsigned v)
    ensures (result == v)
{
    Line lines[2] = {{v, 1u}, {2u, 3u}};
    for (Line& line : lines) {
        line.quantity = 0u;
    }
    return lines[0].quantity;
}

verified unsigned copy_written(unsigned v)
    ensures (result == 0u)
{
    Line lines[2] = {{v, 1u}, {2u, 3u}};
    for (Line line : lines) {
        line.quantity = 0u;
    }
    return lines[0].quantity;
}

verified unsigned row_before(unsigned v)
    ensures (result == 0u)
{
    unsigned table[2][2] = {{1u, 2u}, {3u, 4u}};
    for (auto& row : table) {
        const unsigned first = row[0];
        for (unsigned& cell : row) {
            cell = v;
        }
        if (row[0] != first) {
            return 1u;
        }
    }
    return 0u;
}

verified void written_under_readable(Order* order)
    expects (readable(order))
{
    auto& lines = order->lines;
    for (Line& line : lines) {
        line.quantity = 0u;
    }
}

verified unsigned copied_by_the_program(const Counted (&counts)[2])
    ensures (true)
{
    unsigned last = 0u;
    for (Counted count : counts) {
        last = count.held;
    }
    return last;
}

verified unsigned converted()
    ensures (true)
{
    Reading readings[2] = {{1u}, {2u}};
    unsigned last = 0u;
    for (unsigned level : readings) {
        last = level;
    }
    return last;
}

int main() {
    return 0;
}
