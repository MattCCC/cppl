// SPEC: STDMODEL-011, CLASS-008, CONTRACT-009, STORAGE-005
#include <array>

struct Slots {
    std::array<unsigned, 2> data;

    verified void stale(unsigned value)
        ensures (data[0] == old(data[0]))
    {
        data[0] = value;
    }

    verified unsigned unguarded(unsigned i) const
        ensures (result == data[i])
    {
        return i == 0u ? data[0] : data[1];
    }

    verified void overwritten(unsigned i)
        expects (i == 1u)
        ensures (data[1] == old(data[i]))
    {
        data[1] = 0u;
    }

    verified unsigned other(unsigned i) const
        expects (i == 1u)
        ensures (result == data[i])
    {
        return data[0];
    }
};

// The only projection would agree for every index without a bound.
verified unsigned singleton(std::array<unsigned, 1> values, unsigned i)
    ensures (result == values[i])
{
    return values[0];
}

pure unsigned unchecked(std::array<unsigned, 1> values, unsigned i) {
    return values[i];
}

verified unsigned use_unchecked(std::array<unsigned, 1> values, unsigned i)
    ensures (result == unchecked(values, i))
{
    return values[0];
}

int main() {
    return 0;
}
