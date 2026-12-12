// SPEC: EXCEPT-001, EXCEPTCONCUR-002, CLASS-005
// The accepted twin of `negative/throwing_library_callee.cpp`. A verified
// function whose every standard-library operation is declared not to throw,
// as `size` and `clear` are, is shown not to end by an exception, and so is
// one declared `noexcept` whose body runs only such operations. Either may be
// called while a local whose destructor this body runs is alive: the
// destructor runs only where the local's scope ends normally.
#include <cstddef>
#include <cstdio>
#include <vector>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified std::size_t counted(const std::vector<unsigned>& values)
    ensures (result == values.size())
{
    return values.size();
}

verified void emptied(std::vector<unsigned>& out) noexcept
    ensures (out.size() == 0ul)
{
    out.clear();
}

verified std::size_t guarded_count(const std::vector<unsigned>& values)
    ensures (result == values.size())
{
    Lock lock{1u};
    const std::size_t count = counted(values);
    lock.held = 0u;
    return count;
}

verified std::size_t guarded_clear(std::vector<unsigned>& out)
    ensures (result == 0ul)
{
    Lock lock{1u};
    emptied(out);
    lock.held = 0u;
    return out.size();
}

int main() {
    std::vector<unsigned> values{1u, 2u, 3u};
    const std::size_t before = guarded_count(values);
    const std::size_t after = guarded_clear(values);
    std::printf("%zu %zu\n", before, after);
    return 0;
}
