// SPEC: CONTRACT-011, CLASS-004, CLASS-011, EXCEPT-001, EXCEPTCONCUR-003
// Refused: the temporary "called" makes is five wide, not four.
// A temporary a verified constructor makes is the object the constructor's
// contract states, wherever it stands: passed by value or by reference to
// const, converted from an argument, returned, assigned, read member by member,
// called on, tested by a condition, or thrown.
struct Range {
    unsigned low;
    unsigned high;

    verified Range(unsigned from, unsigned length)
        expects (from <= 100u && length <= 100u)
        ensures (low == from && high == from + length) : low(from), high(from + length)
    {
    }

    verified Range(unsigned at)
        ensures (low == at && high == at) : low(at), high(at)
    {
    }

    verified unsigned width() const
        expects (low <= high)
        ensures (result == high - low)
    {
        return high - low;
    }
};

struct Failure {
    unsigned code;

    verified Failure(unsigned reported)
        ensures (code == reported) : code(reported)
    {
    }
};

verified unsigned by_value(Range range)
    expects (range.low <= range.high)
    ensures (result == range.high - range.low)
{
    return range.high - range.low;
}

verified unsigned by_reference(const Range& range)
    expects (range.low <= range.high)
    ensures (result == range.high - range.low)
{
    return range.high - range.low;
}

verified unsigned passed(unsigned from)
    expects (from <= 50u)
    ensures (result == 6u)
{
    const unsigned first = by_value(Range(from, 2u));
    return first + by_reference(Range{from, 4u});
}

verified unsigned converted(unsigned at)
    ensures (result == 0u)
{
    return by_reference(at);
}

verified Range returned(unsigned from)
    expects (from <= 50u)
    ensures (result.low == from && result.high == from + 2u)
{
    return Range(from, 2u);
}

verified unsigned selected(unsigned from)
    expects (from <= 50u)
    ensures (result == from + 3u)
{
    return Range(from, 3u).high;
}

verified unsigned called(unsigned from)
    expects (from <= 50u)
    ensures (result == 4u)
{
    return Range(from, 5u).width();
}

verified unsigned assigned(unsigned from)
    expects (from <= 50u)
    ensures (result == from + 9u)
{
    Range range(1u);
    range = Range(from, 9u);
    return range.high;
}

verified unsigned tested(unsigned from)
    expects (from <= 50u)
    ensures (result == 1u)
{
    if (Range(from, 1u).width() == 1u) {
        return 1u;
    }
    return 0u;
}

verified unsigned guarded(unsigned value)
    ensures (result == value || result == 9u)
{
    try {
        if (value > 8u) {
            throw Failure(value);
        }
    } catch (const Failure&) {
        return 9u;
    }
    return value;
}

int main() {
    const unsigned total = passed(3u) + converted(7u) + returned(4u).high + selected(1u) + called(2u) + assigned(1u) +
                           tested(5u) + guarded(4u) + guarded(40u);
    return total == 45u ? 0 : 1;
}
