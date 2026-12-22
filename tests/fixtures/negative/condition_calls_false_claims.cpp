// Twins of fixtures/condition_calls.cpp: each claims a function ignores what
// the call an `if` condition is wrote, and each is refused (SPEC.md EXPR-002,
// VERIFIED-019).

verified bool take(int& budget, int amount)
    expects (amount >= 0 && budget >= 0)
    ensures (result == (old(budget) >= amount) && (result ==> budget == old(budget) - amount) &&
             (!result ==> budget == old(budget)))
{
    if (budget < amount) {
        return false;
    }
    budget -= amount;
    return true;
}

struct Range {
    int low;
    int high;
};

verified bool align(int a, int b, Range& range)
    ensures (result == (a <= b) && (result ==> range.low == a && range.high == b))
{
    if (a > b) {
        return false;
    }
    range.low = a;
    range.high = b;
    return true;
}

struct Counter {
    int count;

    verified bool bump()
        expects (count >= 0 && count < 1000)
        ensures (count == old(count) + 1 && result)
    {
        count += 1;
        return true;
    }
};

// Claimed to span the two even out of order.
verified int span_of(int a, int b)
    expects (a >= 0 && b >= 0)
    ensures (result == b - a)
{
    Range range{0, 0};
    if (!align(a, b, range)) {
        return -1;
    }
    return range.high - range.low;
}

// Claimed to keep the budget the call spent.
verified int spend_or_keep(int budget)
    expects (budget >= 0)
    ensures (result == budget)
{
    int left = budget;
    if (take(left, 5)) {
        return left;
    }
    return left;
}

// Claimed to leave the counter as it was.
verified int bumped(int start)
    expects (start >= 0 && start < 1000)
    ensures (result == start)
{
    Counter counter{start};
    if (!counter.bump()) {
        return -1;
    }
    return counter.count;
}

int main() {
    return span_of(1, 2) == 1 && spend_or_keep(9) == 4 && bumped(4) == 5 ? 0 : 1;
}
