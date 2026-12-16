// SPEC: EXCEPT-001, EXCEPTCONCUR-002, CLASS-004, CLASS-005
// A standard-library operation that is not declared not to throw may end by
// an exception whatever summary models its value: `push_back` may throw
// std::bad_alloc or std::length_error. A verified function that runs one is
// therefore not shown not to end by an exception, so calling it, or the operation
// itself, while a local or a member under construction whose destructor C++ then
// runs is alive owes that destructor its precondition there.
#include <cstddef>
#include <vector>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {
    }
};

verified void grow(std::vector<unsigned>& out)
    ensures (out.size() == 1ul)
{
    out.clear();
    out.push_back(1u);
}

// If `push_back` throws inside `grow`, the destructor of `lock` runs with
// `held` still 1, where its precondition does not hold.
verified unsigned guarded(std::vector<unsigned>& out)
    ensures (result == 0u)
{
    Lock lock{1u};
    grow(out);
    lock.held = 0u;
    return 0u;
}

verified std::size_t filled(unsigned value)
    ensures (result == 1ul)
{
    std::vector<unsigned> values;
    values.push_back(value);
    return values.size();
}

struct Counter {
    Lock lock;
    std::size_t count;

    verified explicit Counter(unsigned value)
        ensures (count == 1ul)
        : lock{1u}, count(filled(value))
    {
        lock.held = 0u;
    }
};

struct Direct {
    Lock lock;
    std::size_t count;

    verified explicit Direct(unsigned value)
        ensures (count == 1ul)
        : lock{1u}, count(0ul)
    {
        std::vector<unsigned> values;
        values.push_back(value);
        count = values.size();
        lock.held = 0u;
    }
};

int main() {
    std::vector<unsigned> values;
    const Counter counter(1u);
    const Direct direct(1u);
    return static_cast<int>(guarded(values) + counter.count + direct.count);
}
