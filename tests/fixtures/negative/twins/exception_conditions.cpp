// The refused twin of `exception_conditions.cpp`: the handler of `written`
// returns what the condition wrote before it threw, which is 2.
// SPEC: EXCEPT-001, EXCEPTCONCUR-003, EXCEPTCONCUR-007, UNSAFE-003, CLASS-005
// An exception ending the condition of an `if`, a loop or a `switch`, or
// leaving an unsafe block, runs the destructor of every local alive and enters
// the handler that catches it, with what was written before it: what the
// condition itself may have written holds no fact there, and what the branch
// it would have selected writes did not happen (Annex K.2, K.3).
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned throwing(unsigned value)
    ensures (result == value && result <= 8u)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified unsigned tested(unsigned value)
    ensures (result == value || result == 0u)
{
    Lock lock{0u};
    unsigned total = 0u;
    try {
        if (throwing(value) > 2u && throwing(value) < 9u) {
            lock.held = 1u;
            total = value;
            lock.held = 0u;
        }
    } catch (...) {
        return total;
    }
    return total;
}

verified unsigned written(unsigned value)
    ensures (result == 1u)
{
    unsigned step = 1u;
    try {
        if (++step > throwing(value)) {
            return 1u;
        }
    } catch (...) {
        return step;
    }
    return step - 1u;
}

verified unsigned counted(unsigned limit)
    ensures (result <= limit)
{
    unsigned step = 0u;
    try {
        while (throwing(step) < limit)
            invariant (step <= limit)
            decreases (limit - step)
        {
            ++step;
        }
    } catch (...) {
        return step;
    }
    return step;
}

verified unsigned chosen(unsigned value)
    ensures (result <= 9u)
{
    Lock lock{0u};
    try {
        switch (throwing(value)) {
            case 1u:
                return 9u;
            default:
                break;
        }
    } catch (...) {
        return 3u;
    }
    return value;
}

verified unsigned contained(unsigned value)
    ensures (result == 4u || result == 8u)
{
    Lock lock{0u};
    try {
        unsafe {
            if (value > 8u) {
                throw 5;
            }
        }
    } catch (...) {
        return 4u;
    }
    return 8u;
}

int main() {
    const unsigned total =
        tested(5u) + tested(9u) + written(1u) + written(9u) + counted(20u) + chosen(1u) + chosen(9u) + contained(9u);
    return total == 32u ? 0 : 1;
}
