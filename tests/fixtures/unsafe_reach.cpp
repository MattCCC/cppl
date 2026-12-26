// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
//
// What still holds after a call whose callee runs an unsafe block: whatever no
// code outside the caller can reach, and what the callee's contract says of
// what it is handed. Every function has a false neighbour in
// negative/unsafe_reach, which claims the same of storage such a block reaches.
#include <array>
#include <cstdio>
#include <optional>
#include <utility>
#include <vector>

namespace {
unsigned* kept = nullptr;
unsigned counter = 0;
} // namespace

// Each of these writes whatever address the program left with it.
verified void tick()
    ensures (true)
{
    unsafe {
        ++counter;
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
}

verified unsigned draw()
    ensures (result == 1u)
{
    unsafe {
        ++counter;
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
    return 1u;
}

verified bool flag()
    ensures (true)
{
    unsafe {
        ++counter;
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
    return true;
}

verified void keep(const unsigned& x)
    ensures (true)
{
    unsafe {
        kept = &const_cast<unsigned&>(x);
    }
}

verified void forget()
    ensures (true)
{
    unsafe {
        kept = nullptr;
    }
}

verified unsigned pass(unsigned x)
    ensures (result == x)
{
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
    return x;
}

verified void look(const unsigned& x)
    ensures (true)
{
    if (x == 7u) {
        return;
    }
}

struct Pair {
    unsigned first;
    unsigned second;
};

struct Guard {
    unsigned held = 1u;
    verified ~Guard()
        ensures (true)
    {
        unsafe {
            if (kept != nullptr) {
                *kept = 99u;
            }
        }
    }
};

// A value read before the call is a value of its own.
verified unsigned read_before(unsigned& r)
    ensures (result == old(r))
{
    const unsigned before = r;
    tick();
    return before;
}

// What is tested after the call holds.
verified unsigned tested_after(unsigned& r)
    ensures (result < 4u)
{
    tick();
    if (r < 4u) {
        return r;
    }
    return 0u;
}

// The callee's contract describes what it is handed, whatever its block did.
verified void set_five(unsigned& x)
    ensures (x == 5u)
{
    tick();
    x = 5u;
}

verified void handed_over(unsigned& r)
    ensures (r == 5u)
{
    set_five(r);
}

// So it does an object only the callee's block writes.
verified void set_first(const Pair& p)
    ensures (p.first == 1u)
{
    unsafe {
        const_cast<Pair&>(p).first = 1u;
    }
    if (p.first != 1u) {
        throw 1;
    }
}

verified unsigned handed_object()
    ensures (result == 1u)
{
    Pair p{0u, 2u};
    set_first(p);
    return p.first;
}

// A call reads its own operands before it runs.
verified unsigned operand(unsigned& r)
    ensures (result == old(r))
{
    return pass(r);
}

// Nobody holds the address of these.
verified unsigned local()
    ensures (result == 3u)
{
    unsigned x = 1u;
    tick();
    x = x + draw();
    if (flag()) {
        x = 2u;
    }
    return x + 1u;
}

verified unsigned looked_at()
    ensures (result == 1u)
{
    unsigned x = 1u;
    look(x);
    tick();
    x = x + 0u;
    return x;
}

verified unsigned copied_in_block()
    ensures (result == 3u)
{
    unsigned original = 3u;
    unsafe {
        unsigned copy = original;
        copy = 7u;
        (void)copy;
    }
    tick();
    return original;
}

verified unsigned several_calls()
    ensures (result == 6u)
{
    unsigned x = 4u;
    x = x + draw() + draw();
    return x;
}

verified unsigned in_a_loop()
    ensures (result == 1u)
{
    unsigned x = 1u;
    for (unsigned i = 0u; i < 4u && draw() == 1u; ++i)
        invariant (i <= 4u && x == 1u)
        decreases (4u - i)
    {
        tick();
        x = x + 0u;
    }
    return x;
}

verified unsigned held_by_an_optional()
    ensures (result == 1u)
{
    const std::optional<unsigned> o{1u};
    tick();
    return *o;
}

verified unsigned beside_a_kept_container()
    ensures (result == 2u)
{
    std::vector<unsigned> a{1u, 2u};
    const std::vector<unsigned> b{1u, 2u};
    keep(a[0]);
    tick();
    return b[1];
}

type Small = unsigned where (self <= 8u);

verified unsigned refined()
    ensures (result <= 8u)
{
    const Small s = 3u;
    tick();
    return s;
}

// Handed over, but read before that or written after the last such call.
verified unsigned handed_afterwards()
    ensures (result == 1u)
{
    unsigned x = 1u;
    tick();
    const unsigned y = x;
    keep(x);
    x = 2u;
    return y;
}

verified unsigned written_again()
    ensures (result == 1u)
{
    unsigned x = 1u;
    keep(x);
    tick();
    x = 1u;
    return x;
}

verified unsigned kept_on_another_path(bool b)
    ensures (result == 1u)
{
    unsigned x = 1u;
    if (b) {
        keep(x);
        return 1u;
    }
    tick();
    x = x + 0u;
    return x;
}

// Each round of a loop makes a local of its own.
verified unsigned made_anew()
    ensures (result == 1u)
{
    unsigned y = 1u;
    for (unsigned i = 0u; i < 2u; ++i)
        invariant (i <= 2u && y == 1u)
        decreases (2u - i)
    {
        unsigned x = 1u;
        tick();
        y = x;
        keep(x);
        forget();
    }
    return y;
}

// A complete `const` object keeps its value, whoever holds its address.
verified unsigned constant()
    ensures (result == 4u)
{
    const unsigned x = 1u;
    const Pair p{1u, 2u};
    keep(x);
    keep(p.first);
    tick();
    return x + p.first + p.second;
}

verified unsigned constant_parameter(const Pair p)
    ensures (result == p.first)
{
    tick();
    return p.first;
}

// A caller may hold the address of a parameter, and not of a copy of it.
verified unsigned copied(Pair p)
    ensures (result == p.first)
{
    Pair own = p;
    tick();
    own.second = 0u;
    return own.first;
}

verified unsigned scalar_parameter(unsigned x)
    ensures (result == old(x))
{
    tick();
    x = x + 0u;
    return x;
}

// An object a call returns, whose address nobody kept.
verified Pair made()
    ensures (result.first == 1u)
{
    tick();
    Pair p{1u, 2u};
    p.second = 3u;
    return p;
}

verified unsigned returned_object()
    ensures (result == 1u)
{
    Pair x = made();
    tick();
    x.second = 0u;
    return x.first;
}

verified unsigned returned_scalar()
    ensures (result == 1u)
{
    unsigned x = draw();
    tick();
    x = x + 0u;
    return x;
}

// An element gives no way back to the container that owns it, whose length
// stays.
verified bool beside_a_kept_element()
    ensures (result)
{
    std::vector<unsigned> v{1u, 2u};
    keep(v[0]);
    tick();
    return v.size() == 2u;
}

verified unsigned beside_another_copy()
    ensures (result == 1u)
{
    auto [x, y] = Pair{1u, 2u};
    auto [z, w] = Pair{3u, 4u};
    keep(z);
    tick();
    y = w;
    return x;
}

verified bool moved_on()
    ensures (result)
{
    std::vector<unsigned> v{1u, 2u};
    const std::vector<unsigned> w = std::move(v);
    const unsigned before = w[0];
    tick();
    return w[0] == before;
}

verified bool moved_over()
    ensures (result)
{
    std::vector<unsigned> v{1u, 2u};
    std::vector<unsigned> w{3u};
    w = std::move(v);
    const unsigned before = w[0];
    tick();
    return w[0] == before;
}

struct Own {
    unsigned value;
    verified explicit Own(unsigned x)
        ensures (value == x)
        : value(x)
    {}
};

struct Copy {
    unsigned value;
    verified Copy(const Own& o, unsigned)
        ensures (value == o.value)
        : value(o.value)
    {}
};

verified unsigned a_temporary_in_a_list()
    ensures (result == 1u)
{
    const Copy copy{Own(1u), draw()};
    return copy.value;
}

// The guard ends first, and its block reaches nothing of the other object.
struct Shallow {
    unsigned depth;
    verified ~Shallow()
        expects (depth <= 3u)
        ensures (true)
    {}
};

verified void beside_a_destructor()
    ensures (true)
{
    Shallow shallow{1u};
    Guard guard;
    guard.held = shallow.depth;
}

// The elements of a braced list are read in the order they are written.
verified unsigned listed_before(unsigned& r)
    ensures (result == old(r))
{
    const Pair p{r, draw()};
    return p.first;
}

// The returned value is read before the destructor runs.
verified unsigned before_the_destructor(unsigned& r)
    ensures (result == old(r))
{
    Guard guard;
    guard.held = 2u;
    return r;
}

// An exception out of the call, or one that throws what the call returned, finds
// the storage nobody holds as it was.
verified unsigned draw_or_throw(bool b)
    ensures (result == 1u)
{
    tick();
    if (b) {
        throw 1;
    }
    return 1u;
}

verified unsigned beside_a_thrown_value(bool b)
    ensures (result == 4u)
{
    unsigned x = 4u;
    try {
        throw draw_or_throw(b);
    } catch (...) {
        return x;
    }
}

verified unsigned captured_by_value()
    ensures (result == 1u)
{
    const unsigned x = 1u;
    const auto g = [x] {
        tick();
        return x;
    };
    return g();
}

// A pointer keeps its own value, and what is asked of it before the call.
verified unsigned lowest(const unsigned* p)
    expects (readable(p))
    ensures (result <= 7u)
{
    return *p & 7u;
}

verified bool asked_before(const unsigned* p)
    expects (readable(p))
    expects (p != nullptr)
    ensures (result)
{
    const unsigned a = lowest(p);
    const unsigned b = *p;
    const bool same = b == *p;
    tick();
    return p != nullptr && a <= 7u && same;
}

verified bool is_null(const unsigned* p)
    ensures (result == (p == nullptr))
{
    return p == nullptr;
}

verified bool asked_afterwards(const unsigned* p)
    expects (readable(p))
    expects (p != nullptr)
    ensures (!result)
{
    tick();
    return is_null(p);
}

// Its own storage a body lends anew where it makes the call.
verified unsigned lent_afterwards()
    ensures (result <= 7u)
{
    const std::vector<unsigned> v{1u, 2u};
    tick();
    return lowest(v.data());
}

int main() {
    unsigned failed = 0;
    const auto check = [&failed](const char* name, bool held) {
        if (!held) {
            std::printf("%s\n", name);
            ++failed;
        }
        kept = nullptr;
    };
    unsigned shared = 7u;
    const auto held = [&shared] {
        shared = 7u;
        kept = &shared;
    };
    held();
    check("read_before", read_before(shared) == 7u);
    held();
    check("tested_after", tested_after(shared) < 4u);
    held();
    handed_over(shared);
    check("handed_over", shared == 5u);
    check("handed_object", handed_object() == 1u);
    held();
    check("operand", operand(shared) == 7u);
    check("local", local() == 3u);
    check("looked_at", looked_at() == 1u);
    check("copied_in_block", copied_in_block() == 3u);
    check("several_calls", several_calls() == 6u);
    check("in_a_loop", in_a_loop() == 1u);
    check("held_by_an_optional", held_by_an_optional() == 1u);
    check("beside_a_kept_container", beside_a_kept_container() == 2u);
    check("refined", refined() <= 8u);
    check("handed_afterwards", handed_afterwards() == 1u);
    check("written_again", written_again() == 1u);
    check("kept_on_another_path", kept_on_another_path(false) == 1u && kept_on_another_path(true) == 1u);
    check("made_anew", made_anew() == 1u);
    check("constant_parameter", constant_parameter(Pair{1u, 2u}) == 1u);
    check("copied", copied(Pair{1u, 2u}) == 1u);
    check("scalar_parameter", scalar_parameter(6u) == 6u);
    check("returned_object", returned_object() == 1u);
    check("returned_scalar", returned_scalar() == 1u);
    check("beside_a_kept_element", beside_a_kept_element());
    check("beside_another_copy", beside_another_copy() == 1u);
    check("moved_on", moved_on());
    check("moved_over", moved_over());
    check("a_temporary_in_a_list", a_temporary_in_a_list() == 1u);
    beside_a_destructor();
    held();
    check("listed_before", listed_before(shared) == 7u);
    held();
    check("before_the_destructor", before_the_destructor(shared) == 7u);
    check("beside_a_thrown_value", beside_a_thrown_value(false) == 4u && beside_a_thrown_value(true) == 4u);
    check("captured_by_value", captured_by_value() == 1u);
    held();
    check("asked_before", asked_before(&shared));
    held();
    check("asked_afterwards", !asked_afterwards(&shared));
    check("lent_afterwards", lent_afterwards() == 1u);
    return failed == 0u ? 0 : 1;
}
