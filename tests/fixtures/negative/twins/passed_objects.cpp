// Refused twin of fixtures/passed_objects.cpp (tests/negative/refused_twins.sh): the same
// program, except that `released` ends without meeting the precondition of its
// parameter's destructor.
// SPEC: CLASS-020, CLASS-015, CLASS-005, CONTRACT-012, EXCEPT-001
// Objects passed by value whose classes have destructors of their own. C++
// leaves it to the implementation whether a parameter is destroyed where its
// function returns or where the calling full-expression ends, and its function
// is the last code that writes it, so the function owes the destructor's
// precondition wherever it ends: at each `return`, past its last statement and
// where an exception leaves it. The caller initializes the parameter, by a
// copy of an object it tracks or from a braced list, and destroys nothing. A
// parameter of a standard library class whose destruction runs none of the
// program's destructors owes nothing. Every function below is proven; the
// refused counterparts are driven by `negative/struct_values.sh`.
#include <cstdio>
#include <deque>
#include <list>
#include <map>
#include <memory>
#include <stack>
#include <stdexcept>
#include <string>
#include <vector>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
        ensures (old(held) == 0u)
    {}
};

struct Count {
    unsigned seen;

    verified ~Count()
        ensures (true)
    {}
};

class Slot {
    unsigned taken;

  public:
    verified explicit Slot(unsigned start)
        ensures (taken == start) : taken(start) {}

    verified void release()
        ensures (taken == 0u)
    {
        taken = 0u;
    }

    verified ~Slot()
        expects (taken == 0u)
    {}
};

struct Pair {
    unsigned id;
    Lock locks[2];
};

struct Derived : Lock {
    unsigned id;
};

// What the parameter holds where the function returns is what its destructor
// is handed, not what it was passed with.
verified unsigned released(Lock lock, unsigned value)
    ensures (result == value)
{
    return value;
}

// The contract states the precondition of the parameter as it is passed.
verified unsigned handed(const Lock lock)
    expects (lock.held == 0u)
    ensures (result == 0u)
{
    return lock.held;
}

verified unsigned unnamed(unsigned value, Count)
    ensures (result == value)
{
    return value;
}

verified void forget(Count count)
    ensures (true)
{
    count.seen = 0u;
}

// Each path ends both lifetimes, and that of the local alive there.
verified unsigned paths(Lock first, Lock second, bool early)
    ensures (result <= 1u)
{
    first.held = 0u;
    if (early) {
        second.held = 0u;
        return 1u;
    }
    Lock third{0u};
    second.held = third.held;
    return 0u;
}

verified unsigned summed(Count count, unsigned limit)
    expects (limit <= 8u)
    ensures (result == limit)
{
    unsigned index = 0u;
    while (index < limit)
        invariant (index <= limit)
        decreases (limit - index)
    {
        count.seen = index;
        index = index + 1u;
    }
    return index;
}

verified unsigned members(Pair pair)
    expects (pair.locks[0].held == 0u)
    ensures (result <= 4294967295u)
{
    pair.locks[1].held = 0u;
    return pair.id;
}

verified unsigned based(Derived derived)
    ensures (result == 1u)
{
    derived.held = 0u;
    return 1u;
}

verified unsigned slotted(Slot slot)
    ensures (result == 2u)
{
    slot.release();
    return 2u;
}

template <class T>
verified unsigned templated(T value)
    ensures (result == 3u)
{
    return 3u;
}

struct Desk {
    unsigned id;

    verified unsigned take(Count count) const
        ensures (result == id)
    {
        return id;
    }
};

verified unsigned bounded(unsigned value)
    ensures (result <= 8u)
{
    if (value > 8u) {
        throw 1;
    }
    return value;
}

// An exception leaving the function destroys the parameter too.
verified unsigned unwound(Lock lock, unsigned value)
    ensures (result <= 8u)
{
    lock.held = 0u;
    return bounded(value);
}

// The caller's object is its own: the copy's destruction is the callee's, and
// each owes the precondition where it ends.
verified unsigned copied()
    ensures (result == 5u)
{
    Lock lock{0u};
    return released(lock, 5u);
}

verified unsigned moved()
    ensures (result == 6u)
{
    Lock lock{0u};
    return released(static_cast<Lock&&>(lock), 6u);
}

verified unsigned listed()
    ensures (result == 7u)
{
    return released({3u}, 7u);
}

verified unsigned cast()
    ensures (result == 8u)
{
    return released(Lock{3u}, 8u);
}

verified unsigned passed_on(Lock lock)
    ensures (result == 1u)
{
    lock.held = 0u;
    return handed(lock) + 1u;
}

verified unsigned stated()
    ensures (result == 4u)
{
    Count count{2u};
    forget(count);
    forget(Count{1u});
    forget({1u});
    return unnamed(4u, count);
}

verified unsigned checked(unsigned value)
    ensures (result <= 8u)
{
    if (value > 8u) {
        throw 7;
    }
    return value;
}

verified unsigned zero(unsigned value)
    ensures (result == 0u)
{
    return value - value;
}

struct Later {
    unsigned id;
    Lock lock;
};

// Nothing is destroyed where the first initializer ends by an exception, and
// no initializer after the first member's does.
verified unsigned built(unsigned value)
    ensures (result <= 9u)
{
    Later later{checked(value), {1u}};
    Lock held[2]{{1u}, {zero(value)}};
    later.lock.held = 0u;
    held[0].held = 0u;
    return later.id + held[1].held;
}

// None of these runs a destructor of the program's.
verified unsigned library(std::list<int> list, std::deque<unsigned> deque, std::map<int, std::string> map,
                          std::unique_ptr<int> pointer, std::stack<int> stack, std::runtime_error error,
                          std::list<std::vector<int>> nested)
    ensures (result == 9u)
{
    return 9u;
}

int main() {
    Desk desk{11u};
    std::printf("%u %u %u %u %u\n", copied(), moved(), listed(), cast(), stated());
    std::printf("%u %u %u %u\n", paths(Lock{1u}, Lock{1u}, true), paths(Lock{1u}, Lock{1u}, false),
                summed(Count{0u}, 3u), members(Pair{10u, {{0u}, {1u}}}));
    Derived derived;
    derived.held = 0u;
    derived.id = 1u;
    Slot slot(0u);
    std::printf("%u %u %u %u\n", based(derived), slotted(slot), templated(Count{0u}), desk.take(Count{0u}));
    unsigned caught = 0u;
    try {
        caught = unwound(Lock{1u}, 9u);
    } catch (int thrown) {
        caught = static_cast<unsigned>(thrown);
    }
    std::printf("%u %u %u %u\n", unwound(Lock{1u}, 2u), caught, passed_on(Lock{1u}),
                library({1}, {2u}, {}, nullptr, {}, std::runtime_error("unused"), {}));
    std::printf("%u\n", built(6u));
    return 0;
}
