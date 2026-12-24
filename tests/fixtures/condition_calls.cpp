// A call that writes what it is handed, standing as the whole condition of an
// `if`, or as the operand of `!` there (SPEC.md EXPR-002, VERIFIED-019). It
// runs once, as a step of its own before either branch, and both branches
// continue from what it wrote. Its twin,
// fixtures/negative/condition_calls_false_claims.cpp, claims each function
// ignores what the call wrote, and fixtures/negative/condition_calls_refusals.cpp
// holds the conditions whose order of effects is not a single step.

// Takes `amount` from `budget` when it holds that much, and leaves it
// otherwise.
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

// Writes `a` and `b` to `range` when they are in order, a call that both
// answers a question and writes its out-parameter.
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

// Under `!`, the form `if (!align(a, b, range)) return ...;` takes.
// SPEC: EXPR-002, VERIFIED-019
verified int span_of(int a, int b)
    expects (a >= 0 && b >= 0)
    ensures ((a <= b ==> result == b - a) && (a > b ==> result == -1))
{
    Range range{0, 0};
    if (!align(a, b, range)) {
        return -1;
    }
    return range.high - range.low;
}

// The whole condition, read after the call wrote what follows reads.
// SPEC: EXPR-002, VERIFIED-019
verified int spend_or_keep(int budget)
    expects (budget >= 0)
    ensures ((budget >= 5 ==> result == budget - 5) && (budget < 5 ==> result == budget))
{
    int left = budget;
    if (take(left, 5)) {
        return left;
    }
    return left;
}

// A member function writing its object.
// SPEC: EXPR-002, CLASS-011
verified int bumped(int start)
    expects (start >= 0 && start < 1000)
    ensures (result == start + 1)
{
    Counter counter{start};
    if (!counter.bump()) {
        return -1;
    }
    return counter.count;
}

int main() {
    const bool ordered = span_of(2, 7) == 5 && span_of(7, 2) == -1;
    const bool spent = spend_or_keep(9) == 4 && spend_or_keep(3) == 3;
    return ordered && spent && bumped(4) == 5 ? 0 : 1;
}
