// What a read of volatile storage yields may change by means no statement of the
// program shows. None of these contracts holds of every such read, and four of
// the bodies divide by zero, read outside an array or overflow an int.
#include <vector>

struct Registers
{
    unsigned status;
    int level;
    unsigned cells[2];
};

struct Device
{
    Registers bank;
    volatile unsigned data;
};

struct Board
{
    volatile Registers banks[2];
};

using Mapped = const volatile Registers;

verified bool of_a_class(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    return p->status == p->status;
}

verified bool by_an_alias(Mapped* p)
    expects (readable(p))
    ensures (result)
{
    return p->status == p->status;
}

verified bool of_a_member(const volatile Device* p)
    expects (readable(p))
    ensures (result)
{
    return p->bank.status == p->bank.status;
}

verified bool of_an_element(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    return p->cells[1] == p->cells[1];
}

verified bool of_a_volatile_member(const Device* p)
    expects (readable(p))
    ensures (result)
{
    return p->data == p->data;
}

verified bool of_a_volatile_element(const Board* p)
    expects (readable(p))
    ensures (result)
{
    return p->banks[0].status == p->banks[0].status;
}

verified bool of_one_object_of_several(const volatile Registers* p)
    expects (readable(p, 2u))
    ensures (result)
{
    return p[1].status == p[1].status;
}

verified bool at_an_index(const volatile Registers* p, unsigned i)
    expects (i < 2u && readable(p, 2u))
    ensures (result)
{
    return p[i].status == p[i].status;
}

verified bool of_a_scalar(const volatile unsigned* p)
    expects (readable(p))
    ensures (result)
{
    return *p == *p;
}

// The value tested is not the value used.
verified unsigned divided(const volatile Registers* p)
    expects (readable(p))
    ensures (true)
{
    if (p->status != 0u) {
        return 10u / p->status;
    }
    return 0u;
}

verified unsigned indexed(const volatile Registers* p, const unsigned* cells)
    expects (readable(p) && readable(cells, 4u))
    ensures (true)
{
    if (p->status < 4u) {
        return cells[p->status];
    }
    return 0u;
}

verified int limited(const volatile Registers* p)
    expects (readable(p))
    ensures (result >= 0)
{
    if (p->level > 0) {
        return p->level;
    }
    return 0;
}

// What was written need not be what is read.
verified unsigned read_back(volatile Registers* p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p->status = 1u;
    return p->status;
}

verified void updated(volatile Registers* p)
    expects (readable(p) && writable(p))
    ensures (true)
{
    p->level = 1;
    p->level += 1;
}

verified void stepped(volatile Registers* p)
    expects (readable(p) && writable(p))
    ensures (true)
{
    p->level = 1;
    ++p->level;
}

verified bool by_reference(const Device& device)
    ensures (result)
{
    return device.data == device.data;
}

// A clause reads no volatile storage either (SPEC.md SPECEXPR-001).
verified unsigned stated(const Device& device)
    ensures (result == device.data)
{
    return 1u;
}

// Clang shows what stands in braces as it is written, without its read.
struct Pair
{
    unsigned x;
    unsigned y;
};

verified bool in_braces(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    const Pair pair{p->status, p->status};
    return pair.x == pair.y;
}

verified bool in_an_array(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    const unsigned both[2] = {p->status, p->status};
    return both[0] == both[1];
}

verified bool in_a_list(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    const std::vector<unsigned> both{p->status, p->status};
    return both[0] == both[1];
}

verified Pair returned_in_braces(const volatile Registers* p)
    expects (readable(p))
    ensures (result.x == result.y)
{
    return {p->status, p->status};
}

verified unsigned read_back_in_braces(volatile Registers* p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p->status = 1u;
    const Pair pair{p->status, 0u};
    return pair.x;
}

int main()
{
    return 0;
}
