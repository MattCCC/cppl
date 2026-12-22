// Where a call that writes what it is handed is still refused in a
// condition, one function each (SPEC.md EXPR-002, VERIFIED-019, VERIFIED-021):
// beside another call that writes what the first does not, where C++ does not
// sequence the two ([intro.execution]); inside an arithmetic expression; under
// a conversion that changes the value it returns; as an operand of `&&` and
// of `||`, where the other operand runs on some routes only; as a loop's
// condition; and as the condition of a `?:`. Twin of
// fixtures/condition_calls.cpp, where each call is the whole `if` condition.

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

verified int bump(int& count)
    expects (count >= 0 && count < 1000)
    ensures (result == old(count) && count == old(count) + 1)
{
    const int was = count;
    count += 1;
    return was;
}

// Two calls of one comparison, which C++ does not sequence.
verified bool both(int a, int b)
    expects (a >= 0 && b >= 0)
    ensures (true)
{
    int x = a;
    int y = b;
    if (take(x, 1) == take(y, 1)) {
        return true;
    }
    return false;
}

// A call inside an arithmetic leaf.
verified int bumped_sum(int start)
    expects (start >= 0 && start < 1000)
    ensures (true)
{
    int count = start;
    if (bump(count) + 1 > 1) {
        return count;
    }
    return 0;
}

// A call whose `int` result the condition converts to `bool`.
verified int nonzero(int start)
    expects (start >= 0 && start < 1000)
    ensures (true)
{
    int count = start;
    if (bump(count)) {
        return count;
    }
    return 0;
}

// Two calls joined by `&&`: the second runs only after the first succeeded.
verified int spend_twice(int budget)
    expects (budget >= 0)
    ensures (true)
{
    int left = budget;
    if (take(left, 3) && take(left, 3)) {
        return left;
    }
    return left;
}

// Two calls joined by `||`: the second runs only after the first failed.
verified int spend_either(int first, int second)
    expects (first >= 0 && first <= 1000 && second >= 0 && second <= 1000)
    ensures (true)
{
    int a = first;
    int b = second;
    if (take(a, 4) || take(b, 4)) {
        return a + b;
    }
    return a + b;
}

// A loop's condition.
verified int drained(int budget)
    expects (budget >= 0 && budget < 100)
    ensures (true)
{
    int left = budget;
    while (take(left, 1))
        invariant (left >= 0 && left <= budget)
        decreases (static_cast<unsigned>(left))
    {
    }
    return left;
}

// The condition of a `?:`.
verified int chosen(int budget)
    expects (budget >= 0)
    ensures (true)
{
    int left = budget;
    return take(left, 1) ? left : -1;
}

int main() {
    return both(1, 2) && bumped_sum(1) == 2 && nonzero(1) == 2 && spend_twice(8) == 2 && spend_either(1, 6) == 3 &&
                   drained(3) == 0 && chosen(2) == 1
               ? 0
               : 1;
}
