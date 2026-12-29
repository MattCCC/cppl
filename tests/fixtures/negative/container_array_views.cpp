// SPEC: STDMODEL-014, STDMODEL-011, STDOBL-015, DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-010, UNSAFE-003
// A span local formed from a whole `std::array` names that array's elements.
// Each claim below holds only where the span is taken for storage of its own,
// for a longer or initialized range, or for something a later write cannot
// reach; each use in the second half would name the array's storage in a way
// nothing follows. Accepted twins: `fixtures/container_array_views.cpp`.
#include <array>
#include <cstddef>
#include <span>

struct Row {
    std::array<unsigned, 3> items;
};

verified void touch(std::array<unsigned, 3>& a)
    ensures (true)
{}

verified void inc(unsigned& x)
    expects (x < 100u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

verified unsigned sum(std::span<const unsigned> s)
    expects (readable(s))
    ensures (result == result)
{
    return 0u;
}

verified unsigned past_end()
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s[3];
}

verified unsigned unbounded(std::size_t i)
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s[i];
}

verified unsigned one_too_many(std::size_t i)
    expects (i <= 3u)
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s[i];
}

verified unsigned no_first()
    ensures (result == result)
{
    std::array<unsigned, 0> a{};
    const std::span<unsigned> s(a);
    return s.front();
}

verified unsigned unassigned()
    ensures (result == result)
{
    std::array<unsigned, 3> a;
    const std::span<unsigned> s(a);
    return s[1];
}

verified std::size_t longer()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.size();
}

verified unsigned wrong_end()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.back();
}

verified unsigned copy_assumed()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[1] = 9u;
    return a[1];
}

verified unsigned write_at_a_term(std::size_t i)
    expects (i < 3u)
    ensures (result == 1u)
{
    std::array<unsigned, 3> a{1u, 1u, 1u};
    const std::span<unsigned> s(a);
    s[i] = 9u;
    return a[0];
}

verified unsigned array_write_missed()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    a[1] = 9u;
    return s[1];
}

verified unsigned views_apart()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    const std::span<unsigned> t(a);
    s[1] = 9u;
    return t[1];
}

verified unsigned kept_through_call()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    touch(a);
    return s[1];
}

verified unsigned kept_through_unsafe_view()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    unsafe {
        s[1] = 9u;
    }
    return a[1];
}

verified unsigned kept_through_unsafe_array()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    unsafe {
        a[1] = 9u;
    }
    return s[1];
}

verified unsigned kept_through_loop()
    ensures (result == 1u)
{
    std::array<unsigned, 3> a{1u, 1u, 1u};
    const std::span<unsigned> s(a);
    for (std::size_t i = 0; i < 3u; ++i)
        invariant (i <= 3u && a[0] == 1u)
        decreases (3u - i)
    {
        s[0] = 9u;
    }
    return a[0];
}

verified unsigned kept_through_branch(bool c)
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    if (c) {
        s[1] = 9u;
    }
    return a[1];
}

verified unsigned kept_through_handed_element()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    inc(s[1]);
    return a[1];
}

verified unsigned kept_through_reference()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    unsigned& r = s[1];
    r = 9u;
    return a[1];
}

// --- Uses that are neither an element selection nor a size observation.

verified unsigned copies()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> copied(a);
    const std::span<unsigned> t = copied;
    t[1] = 9u;
    return a[1];
}

verified unsigned hands_on()
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> handed(a);
    return sum(handed);
}

verified unsigned captures()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> captured(a);
    auto write = [=] {
        captured[1] = 9u;
    };
    write();
    return a[1];
}

// An unevaluated operand names the span without capturing it.
verified std::size_t measures()
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> measured(a);
    auto width = [] {
        return sizeof(measured[1]);
    };
    return width();
}

verified unsigned iterates()
    ensures (result == result)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> walked(a);
    unsigned last = 0u;
    for (unsigned x : walked)
        invariant (true)
    {
        last = x;
    }
    return last;
}

verified std::size_t narrows()
    ensures (result == 1u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> narrowed(a);
    return narrowed.first(1u).size();
}

verified unsigned takes_data()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> pointed(a);
    unsafe {
        unsigned* p = pointed.data();
        p[1] = 9u;
    }
    return a[1];
}

verified unsigned reassigns()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    std::array<unsigned, 3> b{1u, 2u, 3u};
    std::span<unsigned> moved(a);
    std::span<unsigned> other(b);
    moved = other;
    moved[1] = 9u;
    return a[1];
}

// --- Arrays that are not a whole local or by-value parameter.

verified unsigned of_reference(std::array<unsigned, 3>& a)
    ensures (result == result)
{
    const std::span<unsigned> borrowed(a);
    return borrowed[1];
}

verified unsigned of_member()
    ensures (result == result)
{
    Row r{{1u, 2u, 3u}};
    const std::span<unsigned> inner(r.items);
    return inner[1];
}

verified unsigned of_either(bool c)
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    std::array<unsigned, 3> b{1u, 2u, 3u};
    const std::span<unsigned> chosen(c ? a : b);
    chosen[1] = 9u;
    return a[1];
}

int main() {
    return 0;
}
