// SPEC: CONTRACT-012, CLASS-005, STMT-008, UNSAFE-001
// A destructor is handed what every route left in its object: a `const`
// local's initializer, a call writing a member by reference, a write through
// a pointer in an unsafe block, an assignment whose value is returned before
// the destructor runs, and a write through a name a reference binding
// declares. Each leaves the lock held, so each is refused. A local a label
// introduces, which a backward `goto` destroys before it runs the declaration
// again, and a call that may end by an exception while the lock is alive, are
// refused by name. The accepted twin is `fixtures/objects_adversarial.cpp`.
#include <vector>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified void raise(unsigned& v)
    ensures (v == 1u)
{
    v = 1u;
}

verified unsigned constant(unsigned value)
    ensures (result == value)
{
    const Lock lock{1u};
    return value;
}

verified unsigned called(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    raise(lock.held);
    return value;
}

verified unsigned unsafe_written(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    unsafe {
        Lock* p = &lock;
        p->held = 1u;
    }
    return value;
}

verified unsigned returned_write(unsigned value)
    ensures (result == 1u)
{
    Lock lock{0u};
    return lock.held = 1u;
}

verified unsigned bound_alias(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    auto& [h] = lock;
    h = 1u;
    return value;
}

verified unsigned backward(unsigned value)
    expects (value < 3u)
    ensures (result == 3u)
{
again:
    Lock lock{1u};
    if (value < 3u) {
        value = value + 1u;
        goto again;
    }
    lock.held = 0u;
    return value;
}

verified unsigned pushed(std::vector<unsigned>& values)
    ensures (result == 0u)
{
    Lock lock{1u};
    values.push_back(1u);
    lock.held = 0u;
    return 0u;
}

int main() {
    return 0;
}
