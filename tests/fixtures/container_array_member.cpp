// SPEC: STDMODEL-011, CLASS-008, CONTRACT-009, STORAGE-005
#include <array>

using Pair = std::array<unsigned, 2>;

struct Slots {
    Pair data;

    verified void put(unsigned value)
        ensures (data[0] == value && data[1] == old(data[1]))
    {
        data[0] = value;
    }

    verified void reset(unsigned i)
        expects (i == 1u)
        ensures (data[0] == 0u && data[1] == old(data[i]))
    {
        data[0] = 0u;
    }

    verified unsigned left() const
        ensures (result == data[0])
    {
        return data[0];
    }

    verified unsigned select(unsigned i) const
        expects (i < 2u)
        ensures (result == data[i])
    {
        return i == 0u ? data[0] : data[1];
    }

    verified unsigned guarded(unsigned i) const
        ensures (i >= 2u || result == data[i])
    {
        return i == 0u ? data[0] : data[1];
    }

    verified unsigned known() const
        expects (data[1] == 17u)
        ensures (result == 17u)
    {
        return data[1];
    }
};

int main() {
    Slots slots{{2u, 17u}};
    slots.put(7u);
    slots.reset(1u);
    if (slots.left() != 0u || slots.known() != 17u)
        return 3;
    slots.put(7u);
    if (slots.guarded(2u) != 17u)
        return 2;
    return slots.left() == 7u && slots.select(0u) == 7u && slots.select(1u) == 17u && slots.known() == 17u ? 0 : 1;
}
