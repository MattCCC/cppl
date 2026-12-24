// SPEC: CONTRACT-012, CLASS-005, COVERAGE-056, STMT-008, CONSTRUCT-141
// Verified destructors. Each is verified against its contract: its
// precondition reads its object, which is alive on entry, and its
// postcondition reads a member only as `old(...)`, since the object's lifetime
// has ended where it returns. A local of a class whose destructor is verified
// is destroyed where its lifetime ends, at the end of its block and at every
// jump out of it, the latest declared first, after a returned value is
// computed: each destruction owes the destructor's precondition at the values
// the object's members hold there. The destructors of an object's members and
// elements run with it, after the body of its own. Every function below is
// proven; its refused
// twin (`negative/twins/destructors.cpp`) leaves a lock held where its
// destructor runs, and `negative/destructors.sh` refuses each exit leaving
// the precondition unmet.
#include <cstdio>

struct Depth {
    unsigned level;

    verified explicit Depth(unsigned start)
        expects (start <= 8u)
        ensures (level == start)
        : level(start)
    {}

    verified ~Depth()
        expects (level <= 8u)
        ensures (old(level) <= 8u)
    {}

    verified void enter()
        expects (level < 8u)
        ensures (level == old(level) + 1u)
    {
        level = level + 1u;
    }

    verified void leave()
        expects (level > 0u)
        ensures (level == old(level) - 1u)
    {
        level = level - 1u;
    }
};

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
        ensures (old(held) == 0u);
};

Lock::~Lock() {}

verified unsigned helper(unsigned value)
    expects (value < 8u)
    ensures (result == value + 1u)
{
    return value + 1u;
}

verified unsigned returned(unsigned start)
    expects (start < 8u)
    ensures (result == start + 1u)
{
    Depth depth(start);
    depth.enter();
    return depth.level;
}

verified unsigned released(unsigned value)
    expects (value < 8u)
    ensures (result == value + 1u)
{
    Lock lock{1u};
    const unsigned next = helper(value);
    lock.held = 0u;
    return next;
}

// `Lock{0u}` initializes the local itself (C++17 [dcl.init]), so its
// destructor is owed its precondition of what the list gives it.
verified unsigned listed(unsigned value)
    ensures (result == value)
{
    Lock lock = Lock{0u};
    return value;
}

// A label does not open a scope, so the lock is the block's ([stmt.label]).
verified unsigned labelled(unsigned value)
    ensures (result == value)
{
    if (value == 0u) {
        goto ready;
    }
ready:
    Lock lock{0u};
    return value;
}

verified unsigned nested(unsigned start)
    expects (start < 6u)
    ensures (result == start + 1u)
{
    Depth outer(start);
    Lock lock{0u};
    {
        Depth inner(start);
        inner.enter();
        inner.enter();
    }
    outer.enter();
    return outer.level;
}

verified unsigned looped(unsigned count)
    expects (count <= 8u)
    ensures (result == count)
{
    unsigned total = 0u;
    for (unsigned index = 0u; index < count; index = index + 1u)
        invariant (index <= count && total == index)
        decreases (count - index)
    {
        Lock lock{1u};
        total = total + 1u;
        lock.held = 0u;
        if (index == 2u) {
            continue;
        }
        Depth depth(index);
        if (index == 7u) {
            depth.leave();
        }
    }
    return total;
}

verified unsigned stopped(unsigned count)
    expects (count <= 8u)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
        decreases (count - total)
    {
        Depth depth(total);
        if (total == 3u) {
            break;
        }
        total = total + 1u;
    }
    return total;
}

verified unsigned switched(unsigned value)
    ensures (result == value)
{
    switch (value) {
        case 1u: {
            Lock lock{1u};
            lock.held = 0u;
            break;
        }
        default:
            break;
    }
    return value;
}

verified unsigned jumped(unsigned start)
    expects (start <= 8u)
    ensures (result == start)
{
    {
        Lock lock{0u};
        if (start != 0u) {
            goto done;
        }
        lock.held = 0u;
    }
done:
    return start;
}

struct Holder {
    Lock lock;
    unsigned count;
};

// The elements are destroyed with the array, the last one first.
verified unsigned arrayed(unsigned value)
    ensures (result == value)
{
    Lock locks[2]{{0u}, {1u}};
    locks[1].held = 0u;
    return value;
}

// A member is destroyed with the object holding it.
verified unsigned member(unsigned value)
    ensures (result == value)
{
    Holder holder{{1u}, value};
    holder.lock.held = 0u;
    return holder.count;
}

// The body of an object's destructor runs before its members', so it may
// establish what theirs require.
struct Releasing {
    Lock lock;

    verified ~Releasing()
        ensures (true)
    {
        lock.held = 0u;
    }
};

verified unsigned releasing(unsigned value)
    ensures (result == value)
{
    Releasing owner{{value}};
    return owner.lock.held;
}

int main() {
    std::printf("%u %u %u %u %u\n", returned(3u), released(4u), nested(2u), listed(7u), labelled(9u));
    std::printf("%u %u %u %u\n", looped(8u), stopped(5u), switched(1u), jumped(6u));
    std::printf("%u %u %u\n", arrayed(2u), member(3u), releasing(4u));
    return 0;
}
