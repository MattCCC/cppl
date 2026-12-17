// SPEC: TEMPLATE-001, TEMPLATE-002, CLASS-012, CONTRACT-005
// A parameter declared `auto` makes its function a template, whose contract is
// checked at every specialization the unit instantiates: one constrained, one
// beside a template header, one of a member function and one of an explicit
// object parameter.

template <typename T>
concept Word = sizeof(T) == sizeof(unsigned);

verified unsigned kept(auto x)
    ensures (result == x)
{
    return x;
}

verified bool ordered(const Word auto& low, Word auto high)
    ensures (result == (low <= high))
{
    return low <= high;
}

template <unsigned Limit>
static verified unsigned clamped(auto at)
    expects (Limit != 0u)
    ensures (result < Limit)
{
    return at < Limit ? at : Limit - 1u;
}

template <typename T>
struct Tally {
    T count;

    verified bool holds(auto expected) const
        ensures (result == (count == expected))
    {
        return count == expected;
    }

    verified void put(this auto& self, unsigned value)
        ensures (self.count == value)
    {
        self.count = value;
    }

    verified unsigned read(this const auto& self)
        ensures (result == self.count)
    {
        return self.count;
    }
};

verified unsigned through_kept(unsigned x)
    ensures (result == x)
{
    return kept(x);
}

verified bool through_ordered(unsigned a, unsigned b)
    ensures (result == (a <= b))
{
    return ordered(a, b);
}

verified unsigned through_clamped(unsigned x)
    ensures (result < 8u)
{
    return clamped<8u>(x);
}

verified unsigned through_tally(unsigned x)
    ensures (result == x)
{
    Tally<unsigned> tally{0u};
    tally.put(x);
    return tally.read();
}

verified bool through_holds(unsigned x)
    ensures (result)
{
    const Tally<unsigned> tally{x};
    return tally.holds(x);
}

int main() {
    const bool calls = through_kept(3u) == 3u && through_ordered(2u, 5u) && through_clamped(9u) == 7u;
    return calls && through_tally(4u) == 4u && through_holds(6u) ? 0 : 1;
}
