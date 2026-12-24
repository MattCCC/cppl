// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
//
// A local whose address unsafe code was handed is reached by every later unsafe
// block and by every later call that runs one, however the address got there.
// Each contract is false: the later call writes 99 where the address leads.
#include <array>
#include <utility>
#include <vector>

namespace {
unsigned* kept = nullptr;
} // namespace

verified void tick()
    ensures (true)
{
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
}

verified unsigned draw()
    ensures (result == 1u)
{
    tick();
    return 1u;
}

verified void keep(const unsigned& x)
    ensures (true)
{
    unsafe {
        kept = &const_cast<unsigned&>(x);
    }
}

verified void keep_at(unsigned* p)
    expects (writable(p))
    ensures (true)
{
    unsafe {
        kept = p;
    }
}

struct Pair {
    unsigned first;
    unsigned second;

    verified void hold() const
        ensures (true)
    {
        unsafe {
            kept = &const_cast<unsigned&>(first);
        }
    }
};

struct Self {
    unsigned value;
    verified explicit Self(unsigned x)
        ensures (value == x)
        : value(x)
    {
        unsafe {
            kept = &value;
        }
        value = x;
    }
};

struct Guard {
    unsigned value = 1u;
    verified ~Guard()
        ensures (true)
    {
        tick();
    }
};

verified Pair make()
    ensures (result.first == 1u)
{
    Pair p{1u, 2u};
    keep(p.first);
    p.first = 1u;
    return p;
}

verified unsigned by_reference()
    ensures (result == 1u)
{
    unsigned x = 1u;
    keep(x);
    tick();
    return x;
}

verified unsigned by_a_pointer()
    ensures (result == 1u)
{
    std::vector<unsigned> v{1u, 2u};
    keep_at(v.data());
    v[0] = 1u;
    tick();
    return v[0];
}

verified unsigned by_a_block()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsafe {
        kept = &x;
    }
    x = 1u;
    tick();
    return x;
}

verified unsigned as_the_object()
    ensures (result == 1u)
{
    Pair p{1u, 2u};
    p.hold();
    p.first = 1u;
    tick();
    return p.first;
}

verified unsigned as_the_object_made()
    ensures (result == 1u)
{
    Self s(1u);
    tick();
    return s.value;
}

// From one element's address the next is reached.
verified unsigned beside_what_was_handed()
    ensures (result == 2u)
{
    std::array<unsigned, 2> a{1u, 2u};
    keep(a[0]);
    tick();
    return a[1];
}

verified unsigned through_a_reference()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const unsigned& r = x;
    keep(r);
    tick();
    return x;
}

verified unsigned by_a_capture()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const auto hold = [&x] { keep(x); };
    hold();
    tick();
    return x;
}

verified unsigned in_an_earlier_round()
    ensures (result == 1u)
{
    unsigned x = 1u;
    for (unsigned i = 0u; i < 2u; ++i)
        invariant (i <= 2u && x == 1u)
        decreases (2u - i)
    {
        tick();
        keep(x);
    }
    return x;
}

verified unsigned on_one_path(bool b)
    ensures (result == 1u)
{
    unsigned x = 1u;
    if (b) {
        keep(x);
    }
    tick();
    return x;
}

// `const` protects the vector, and not the elements it owns.
verified unsigned elements_of_a_constant()
    ensures (result == 1u)
{
    const std::vector<unsigned> v{1u, 2u};
    keep(v[0]);
    tick();
    return v[0];
}

verified bool moved_on()
    ensures (result)
{
    std::vector<unsigned> v{1u, 2u};
    keep(v[0]);
    const std::vector<unsigned> w = std::move(v);
    const unsigned before = w[0];
    tick();
    return w[0] == before;
}

// C++ may make the returned local in the place of `p`, whose address the callee
// left with its unsafe code.
verified unsigned returned()
    ensures (result == 1u)
{
    Pair p = make();
    tick();
    p.second = 0u;
    return p.first;
}

verified Pair behind_a_destructor()
    ensures (result.first == 1u)
{
    Guard guard;
    guard.value = 2u;
    return make();
}

// A pair's constructor reads both arguments once both are evaluated.
verified unsigned read_by_a_constructor(unsigned& r)
    ensures (result == old(r))
{
    const std::pair<unsigned, unsigned> p(r, draw());
    return p.first;
}

verified void keep_or_throw(unsigned& x, bool b)
    ensures (!b)
{
    keep(x);
    if (b) {
        throw 1;
    }
}

// The call that threw had kept the address before.
verified unsigned before_an_exception(bool b)
    ensures (result <= 1u)
{
    unsigned x = 1u;
    try {
        keep_or_throw(x, b);
    } catch (int) {
        x = 1u;
        tick();
        return x;
    }
    return 0u;
}

// A name of a structured binding is a part of the copy the binding makes, whose
// other parts can be reached from there.
verified void set_next(unsigned& e)
    ensures (true)
{
    unsafe {
        (&e)[1] = 9u;
    }
}

verified unsigned beside_a_handed_name()
    ensures (result == 2u)
{
    unsigned a[2] = {1u, 2u};
    auto [x, y] = a;
    set_next(x);
    return y;
}

// An assignment moves the elements on as an initialization does.
verified bool moved_over()
    ensures (result)
{
    std::vector<unsigned> v{1u, 2u};
    std::vector<unsigned> w{3u};
    keep(v[0]);
    w = std::move(v);
    const unsigned before = w[0];
    tick();
    return w[0] == before;
}

struct Copy {
    unsigned value;
    verified Copy(const Self& s, unsigned)
        ensures (value == s.value)
        : value(s.value)
    {
    }
};

// The constructor of the temporary kept its address, and the elements of a
// braced list are evaluated in the order they are written.
verified unsigned a_temporary_in_a_list()
    ensures (result == 1u)
{
    const Copy copy{Self(1u), draw()};
    return copy.value;
}

// The last element ends first, and its block writes the one before it.
struct Tail {
    unsigned id;
    verified ~Tail()
        expects (id <= 3u)
        ensures (true)
    {
        unsafe {
            if (id == 0u) {
                this[-1].id = 99u;
            }
        }
    }
};

verified void the_element_before()
    ensures (true)
{
    Tail row[2]{{1u}, {0u}};
}

int main() {
    return 0;
}
