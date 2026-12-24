// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-003, TCB-UNSAFE-004
//
// Every kind of storage the unsafe block of a callee reaches, though the call
// hands it over to nobody: what a caller of the function may have left with it.
// Each contract is false where that block writes the storage it names.
#include <array>
#include <optional>
#include <string>
#include <variant>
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

struct Pair {
    unsigned first;
    unsigned second;
};

struct Fixed {
    const unsigned id;
    unsigned value;
};

struct Loose {
    mutable unsigned value;
    unsigned other;
};

type Small = unsigned where (self <= 8u);

verified unsigned a_reference(const unsigned& r)
    expects (r < 4u)
    ensures (result < 4u)
{
    tick();
    return r;
}

// The bound of an index is one more fact a call ends.
verified unsigned an_index(const std::array<unsigned, 4>& a, const unsigned& i)
    ensures (true)
{
    if (i >= 4u) {
        return 0u;
    }
    tick();
    return a[i];
}

struct Counter {
    unsigned value;

    verified void own_member()
        ensures (value == old(value))
    {
        tick();
    }

    verified unsigned constant_function() const
        ensures (result == old(value))
    {
        tick();
        return value;
    }
};

// `const` where an object is a member says nothing of the object around it.
verified bool a_constant_member(const Fixed& x)
    ensures (result)
{
    const unsigned before = x.id;
    tick();
    return x.id == before;
}

verified unsigned elements(const std::vector<unsigned>& v)
    expects (v.size() == 1u)
    ensures (true)
{
    tick();
    return v[0];
}

verified bool a_string(const std::string& s)
    expects (s.size() == 1u)
    ensures (result)
{
    tick();
    return s.size() == 1u;
}

verified bool a_state(const std::optional<unsigned>& o)
    expects (o.has_value())
    ensures (result)
{
    tick();
    return o.has_value();
}

verified bool an_alternative(const std::variant<unsigned, bool>& v)
    expects (std::holds_alternative<unsigned>(v))
    ensures (result)
{
    tick();
    return std::holds_alternative<unsigned>(v);
}

verified unsigned a_refined_reference(const Small& s)
    ensures (result <= 8u)
{
    tick();
    return s;
}

verified bool behind_a_reference(unsigned (&table)[2])
    ensures (result)
{
    const unsigned& r = table[0];
    const unsigned before = r;
    tick();
    return r == before;
}

// C++ makes what a call or a constructor yields in the parameter's place, so a
// caller may hold its address, and that of a container's storage it moved in.
verified unsigned a_class_parameter(Pair p)
    ensures (result == old(p.first))
{
    tick();
    return p.first;
}

verified bool a_moved_container(std::vector<unsigned> v)
    expects (v.size() == 1u)
    ensures (result)
{
    const unsigned before = v[0];
    tick();
    return v.size() == 1u && v[0] == before;
}

verified bool an_optional_parameter(std::optional<unsigned> o)
    ensures (result)
{
    const bool before = o.has_value();
    tick();
    return o.has_value() == before;
}

verified unsigned a_mutable_member(const Loose x)
    ensures (result == old(x.value))
{
    tick();
    return x.value;
}

// The body's own block reaches it as well.
verified unsigned by_its_own_block(Pair p)
    ensures (result == old(p.first))
{
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
    return p.first;
}

// An object with a member this implementation does not model.
struct Mixed {
    unsigned first;
    long double unmodeled;
    int Pair::* member;
};

verified bool beside_an_unmodeled_member(Mixed m)
    ensures (result)
{
    const unsigned before = m.first;
    tick();
    return m.first == before;
}

// A contract describes an object as the callee's block left it, not as it was
// handed over, or `p.first` would be both 0 and 1 below.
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

verified unsigned an_object_handed_over()
    ensures (result == 3u)
{
    Pair p{0u, 2u};
    set_first(p);
    return p.second;
}

// A block that names one part of a copy reaches the others.
verified unsigned beside_a_name()
    ensures (result == 2u)
{
    unsigned a[2] = {1u, 2u};
    auto [x, y] = a;
    unsafe {
        (&x)[1] = 9u;
    }
    return y;
}

int main() {
    return 0;
}
