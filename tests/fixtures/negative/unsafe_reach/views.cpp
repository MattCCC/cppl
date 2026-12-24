// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042, VERIFIED-043, STDMODEL-015
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
//
// Views across a call whose callee runs an unsafe block. The block may write
// what a caller of the function left with it, reallocate a container the caller
// owns, or end the storage a contract calls readable, and it may keep what a
// view of a local gives it.
#include <span>
#include <vector>

namespace {
unsigned* kept = nullptr;
std::vector<unsigned>* grown = nullptr;
} // namespace

verified void tick()
    ensures (true)
{
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
        if (grown != nullptr) {
            grown->resize(100u);
        }
    }
}

verified void keep_all(std::span<unsigned> s)
    expects (s.size() >= 1u)
    ensures (true)
{
    unsafe {
        kept = &s[0];
    }
}

verified unsigned first_of(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (true)
{
    return s[0];
}

verified unsigned lowest(const unsigned* p)
    expects (readable(p))
    ensures (result <= 7u)
{
    return *p & 7u;
}

verified unsigned read_afterwards(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (true)
{
    tick();
    return s[0];
}

verified unsigned owed_afterwards(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (true)
{
    tick();
    return first_of(s);
}

verified unsigned its_data_owed_afterwards(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (true)
{
    tick();
    return lowest(s.data());
}

// The call may reallocate the caller's vector the view was formed over.
verified unsigned over_a_container(const std::vector<unsigned>& v)
    expects (v.size() >= 1u)
    ensures (true)
{
    const std::span<const unsigned> s(v);
    tick();
    return s[0];
}

verified unsigned kept_through_a_view()
    ensures (result == 1u)
{
    std::vector<unsigned> v{1u, 2u};
    keep_all(v);
    v[0] = 1u;
    tick();
    return v[0];
}

verified unsigned kept_through_a_view_held_in_a_local()
    ensures (result == 1u)
{
    std::vector<unsigned> v{1u, 2u};
    const std::span<unsigned> s(v);
    keep_all(s);
    v[0] = 1u;
    tick();
    return v[0];
}

int main() {
    return 0;
}
