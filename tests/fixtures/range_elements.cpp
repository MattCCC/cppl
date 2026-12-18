// SPEC: LOOP-001, LOOP-004, STMT-005, STDMODEL-019, STORAGE-005, STORAGE-010, VERIFIED-038
// A range-based `for` over an array of records or of arrays: the loop variable
// is another name for the element at each position, or a copy of it, as a
// reference or a local declared from `range[i]` would be. The range may itself
// be a reference: to a row of an array of arrays, to a member array, or to an
// array inside what a pointer designates. Every claim here is proven;
// `negative/range_elements_claims.cpp` claims what the other member, the other
// rows or the array a copy was taken from would hold.
#include <array>
#include <cstdio>

struct Line {
    unsigned quantity;
    unsigned price;

    verified void clear()
        ensures (quantity == 0u && price == old(price))
    {
        quantity = 0u;
    }
};

struct Order {
    Line lines[2];
    unsigned number;
};

class Basket {
  public:
    Line lines[2];

    // A member array named by a reference, ranged over in a member function.
    verified void empty()
        ensures (lines[1].price == old(lines[1].price))
    {
        auto& held = lines;
        for (Line& line : held) {
            line.quantity = 0u;
        }
    }
};

// The member tested is the member kept.
verified unsigned dearest_within(unsigned limit, unsigned price)
    ensures (result <= limit)
{
    Line lines[3] = {{1u, 5u}, {2u, price}, {3u, 7u}};
    unsigned best = 0u;
    for (const Line& line : lines)
        invariant (best <= limit)
    {
        if (line.price <= limit && line.price > best) {
            best = line.price;
        }
    }
    return best;
}

// A write of one member through the loop variable leaves the other of every
// element.
verified unsigned price_kept(unsigned v)
    ensures (result == v)
{
    Line lines[2] = {{1u, v}, {2u, 3u}};
    for (Line& line : lines) {
        line.quantity = 0u;
    }
    return lines[0].price;
}

// A member function called on the loop variable, and what it leaves.
verified unsigned cleared_each()
    ensures (result == 0u)
{
    Line lines[2] = {{1u, 2u}, {3u, 4u}};
    unsigned left = 0u;
    for (Line& line : lines)
        invariant (left == 0u)
    {
        line.clear();
        left = line.quantity;
    }
    return left;
}

// A loop variable that is an object of its own: writing it leaves the array.
verified unsigned copies(unsigned v)
    ensures (result == v)
{
    Line lines[2] = {{v, 1u}, {2u, 3u}};
    for (Line line : lines) {
        line.quantity = 0u;
    }
    return lines[0].quantity;
}

// The elements of a std::array.
verified unsigned packed(unsigned limit)
    ensures (result <= limit)
{
    const std::array<Line, 2> lines{1u, 2u, 3u, 4u};
    unsigned last = 0u;
    for (const auto& line : lines)
        invariant (last <= limit)
    {
        if (line.quantity > limit) {
            break;
        }
        last = line.quantity;
    }
    return last;
}

// The rows of an array of arrays, each ranged over by the name of the row.
verified unsigned largest_cell(unsigned limit)
    ensures (result <= limit)
{
    const unsigned table[2][3] = {{1u, 9u, 4u}, {8u, 2u, 6u}};
    unsigned best = 0u;
    for (const auto& row : table)
        invariant (best <= limit)
    {
        for (const unsigned cell : row)
            invariant (best <= limit)
        {
            if (cell <= limit && cell > best) {
                best = cell;
            }
        }
    }
    return best;
}

verified unsigned filled(unsigned v)
    ensures (result == v)
{
    unsigned table[2][2] = {{1u, 2u}, {3u, 4u}};
    unsigned last = v;
    for (auto& row : table)
        invariant (last == v)
    {
        for (unsigned& cell : row)
            invariant (last == v)
        {
            cell = v;
            last = cell;
        }
        row[1] = v;
        last = row[1];
    }
    return last;
}

// An array a parameter designates.
verified unsigned heaviest(const Line (&lines)[3], unsigned limit)
    ensures (result <= limit)
{
    unsigned best = 0u;
    for (const Line& line : lines)
        invariant (best <= limit)
    {
        if (line.quantity <= limit) {
            best = line.quantity;
        }
    }
    return best;
}

// A std::array passed by value, whose elements the loop alone names.
verified unsigned held_within(std::array<Line, 2> lines, unsigned limit)
    ensures (result <= limit)
{
    unsigned held = 0u;
    for (const Line line : lines)
        invariant (held <= limit)
    {
        if (line.price <= limit) {
            held = line.price;
        }
    }
    return held;
}

// An array inside what a pointer designates, under its capability.
verified void emptied(Order* order)
    expects (readable(order) && writable(order))
{
    auto& lines = order->lines;
    for (Line& line : lines) {
        line.quantity = 0u;
    }
}

int main() {
    std::printf("%u %u %u %u\n", dearest_within(6u, 6u), price_kept(11u), cleared_each(), copies(12u));
    std::printf("%u %u %u %u\n", packed(2u), largest_cell(8u), filled(13u), held_within({{{1u, 2u}, {3u, 4u}}}, 3u));
    Basket basket{{{1u, 2u}, {3u, 4u}}};
    basket.empty();
    std::printf("%u %u %u\n", basket.lines[0].quantity, basket.lines[1].quantity, basket.lines[1].price);
    const Line lines[3] = {{5u, 1u}, {9u, 2u}, {4u, 3u}};
    Order order{{{1u, 2u}, {3u, 4u}}, 7u};
    emptied(&order);
    std::printf("%u %u %u %u\n", heaviest(lines, 5u), order.lines[0].quantity, order.lines[1].quantity,
                order.lines[1].price);
    return 0;
}
