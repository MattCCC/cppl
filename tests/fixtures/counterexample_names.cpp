// The accepted halves of claims whose refusals name a member, a loop's state
// and a call's result in the values that falsify them: each is one step from a
// program tests/negative/counterexamples.sh refuses (SPEC.md CEX-001).

struct Limits {
    unsigned int low;
    unsigned int high;
};

law highest_is_not_above(Limits l)
    expects (l.low == 3u && l.high <= 3u)
    proves (l.high <= l.low);

verified unsigned int counted(unsigned int limit)
    ensures (result <= limit)
{
    unsigned int i = 0u;
    while (i < limit)
        invariant (i <= limit)
        decreases (limit - i)
    {
        ++i;
    }
    return i;
}

verified unsigned int at_most(unsigned int limit)
    ensures (result <= limit)
{
    return counted(limit);
}

int main() {
    const Limits limits{3u, 3u};
    return limits.high <= limits.low && counted(3u) == 3u && at_most(4u) == 4u ? 0 : 1;
}
