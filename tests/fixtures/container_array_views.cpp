// SPEC: STDMODEL-014, STDMODEL-011, STDOBL-015, STDOBL-054
// A span local formed from a whole `std::array` is another name of that
// array's elements: a write through either is read through the other, the
// span's size is the array's extent, and every selection owes the array's
// bound. The refused twins are in `negative/container_array_views.cpp`.
#include <array>
#include <cstddef>
#include <cstdio>
#include <span>

verified void touch(std::array<unsigned, 3>& a)
    ensures (true)
{}

verified void inc(unsigned& x)
    expects (x < 100u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

verified unsigned view_reads(std::size_t i)
    expects (i < 3u)
    ensures (result == 5u)
{
    std::array<unsigned, 3> a{5u, 5u, 5u};
    const std::span<const unsigned> s(a);
    return s[i];
}

verified unsigned view_writes_at_a_term(std::size_t i)
    expects (i < 3u)
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 1u, 1u};
    const std::span<unsigned> s(a);
    s[i] = 9u;
    return a[i];
}

verified unsigned array_write_seen()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    a[1] = 9u;
    return s[1];
}

verified unsigned two_views()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    std::span<unsigned> s = a;
    std::span<const unsigned> t{a};
    s[1] = 9u;
    return t[1];
}

verified std::size_t view_size()
    ensures (result == 3u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.empty() ? 0u : s.size();
}

verified unsigned view_ends()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    return s.front() + s.back();
}

verified unsigned view_in_one_branch(bool c)
    ensures (result == (c ? 9u : 2u))
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    if (c) {
        s[1] = 9u;
    }
    return a[1];
}

verified unsigned view_updates()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    s[1] += 1u;
    ++s[1];
    return a[1];
}

verified unsigned view_of_parameter(std::array<unsigned, 3> a)
    ensures (result == 9u)
{
    const std::span<unsigned> s(a);
    s[1] = 9u;
    return a[1];
}

verified unsigned view_initializes()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a;
    const std::span<unsigned> s(a);
    s[1] = 4u;
    return a[1];
}

verified unsigned view_after_call()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    touch(a);
    s[1] = 4u;
    return a[1];
}

verified unsigned view_after_unsafe()
    ensures (result == 4u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    unsafe {
        s[1] = 9u;
    }
    s[1] = 4u;
    return a[1];
}

verified std::size_t view_of_nothing()
    ensures (result == 0u)
{
    std::array<unsigned, 0> a{};
    const std::span<unsigned> s(a);
    return s.size();
}

verified unsigned view_of_inner_array()
    ensures (result == 2u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    {
        std::array<unsigned, 3> a{4u, 5u, 6u};
        const std::span<unsigned> s(a);
        s[1] = 9u;
    }
    return a[1];
}

verified unsigned view_in_loop()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{9u, 1u, 1u};
    const std::span<unsigned> s(a);
    for (std::size_t i = 1; i < s.size(); ++i)
        invariant (1u <= i && i <= 3u && s[0] == 9u)
        decreases (3u - i)
    {
        s[i] = 5u;
    }
    return a[0];
}

verified unsigned view_of_bools(std::size_t i)
    expects (i < 2u)
    ensures (result == 1u)
{
    std::array<bool, 2> a{true, true};
    const std::span<const bool> s(a);
    return s[i] ? 1u : 0u;
}

verified unsigned view_element_bound()
    ensures (result == 9u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    unsigned& r = s[1];
    r = 9u;
    return a[1];
}

verified unsigned view_element_handed()
    ensures (result == 3u)
{
    std::array<unsigned, 3> a{1u, 2u, 3u};
    const std::span<unsigned> s(a);
    inc(s[1]);
    return a[1];
}

int main() {
    std::printf("%u %u %u %u %zu %u %u %u %u %u %u %u %u %zu %u %u %u %u %u\n", view_reads(2), view_writes_at_a_term(0),
                array_write_seen(), two_views(), view_size(), view_ends(), view_in_one_branch(true),
                view_in_one_branch(false), view_updates(), view_of_parameter({1u, 2u, 3u}), view_initializes(),
                view_after_call(), view_after_unsafe(), view_of_nothing(), view_of_inner_array(), view_in_loop(),
                view_of_bools(1), view_element_bound(), view_element_handed());
    return 0;
}
