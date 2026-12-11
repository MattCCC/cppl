// SPEC: CONTRACT-012, CLASS-005, STMT-008
// A local's destructor runs where its lifetime ends, at the end of its block
// and at every jump that leaves it, and each run owes the destructor's
// precondition. Each function below leaves a guard raised at one such exit.
struct Guard {
    unsigned depth;

    verified explicit Guard(unsigned start)
        ensures (depth == start)
        : depth(start)
    {
    }

    verified ~Guard()
        expects (depth == 0u)
    {
    }
};

verified unsigned returned(unsigned start)
    ensures (result == start)
{
    Guard guard(start);
    return guard.depth;
}

verified unsigned broken(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
    {
        Guard guard(total);
        if (total == 2u) {
            break;
        }
        total = total + 1u;
        guard.depth = 0u;
    }
    return total;
}

verified unsigned continued(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
    {
        total = total + 1u;
        Guard guard(total);
        if (total != 2u) {
            continue;
        }
        guard.depth = 0u;
    }
    return total;
}

verified unsigned jumped(unsigned start)
    ensures (result == 0u)
{
    {
        Guard guard(start);
        if (start != 0u) {
            goto done;
        }
    }
done:
    return 0u;
}

verified unsigned ended(unsigned start)
    ensures (result == start)
{
    {
        Guard guard(0u);
        guard.depth = start;
    }
    return start;
}

verified unsigned switched(unsigned value)
    ensures (result == value)
{
    switch (value) {
        case 1u: {
            Guard guard(value);
            break;
        }
        default:
            break;
    }
    return value;
}

// A label does not open a scope: the guard is the block's, and is destroyed
// at the return ([stmt.label]).
verified unsigned labelled(unsigned start)
    ensures (result == start)
{
    if (start == 0u) {
        goto ready;
    }
ready:
    Guard guard(start);
    return guard.depth;
}

int main() {
    return static_cast<int>(returned(0u) + broken(0u) + continued(0u) + jumped(0u) + ended(0u) + switched(0u) +
                            labelled(0u));
}
