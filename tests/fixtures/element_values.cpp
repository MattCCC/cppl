// SPEC: STORAGE-005, STORAGE-010, STDMODEL-011, STMT-005
// An element selected at a term holds the element its index selects: a read
// of `a[i]` is the place at position `i` of the array, as this body tracks it,
// and a write of `a[i]` leaves every other element of the array as it was and
// gives the one at `i` the value written. The refused twins are in
// `negative/element_values_claims.cpp`.
#include <array>
#include <cstddef>
#include <cstdio>

// A const reference to a std::array: the element at a term is the one the
// contract names at that term.
verified unsigned at_term(const std::array<unsigned, 4>& a, std::size_t i)
    expects (i < 4u)
    ensures (result == a[i])
{
    return a[i];
}

// What the contract states of each element bounds the one selected.
verified unsigned bounded_element(const std::array<unsigned, 4>& a, std::size_t i)
    expects (i < 4u && a[0] < 10u && a[1] < 10u && a[2] < 10u && a[3] < 10u)
    ensures (result < 10u)
{
    return a[i];
}

// A built-in array a reference designates, at an index the contract fixes.
verified unsigned fixed_index(const unsigned (&a)[4], std::size_t i)
    expects (i == 1u)
    ensures (result == a[1])
{
    return a[i];
}

// A local array, built in and std::array, read at a term.
verified unsigned local_builtin(std::size_t i)
    expects (i < 3u)
    ensures (result >= 1u && result <= 3u && result == i + 1u)
{
    const unsigned a[3] = {1u, 2u, 3u};
    return a[i];
}

verified unsigned local_library(int i)
    expects (i >= 0 && i < 3)
    ensures (result == 10u || result == 20u || result == 30u)
{
    const std::array<unsigned, 3> a{10u, 20u, 30u};
    return a[static_cast<std::size_t>(i)];
}

// Two indices into one table.
verified unsigned table_cell(std::size_t i, std::size_t j)
    expects (i < 2u && j < 3u)
    ensures (result == 3u * i + j + 1u)
{
    const unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    return table[i][j];
}

// A write at one term leaves the element at another as it was.
verified unsigned other_term_kept(std::size_t i, std::size_t j)
    expects (i < 4u && j < 4u && i != j)
    ensures (result == j + 1u)
{
    std::array<unsigned, 4> a{1u, 2u, 3u, 4u};
    a[i] = 7u;
    return a[j];
}

// A write at one term is read back at another term with the same value.
verified unsigned same_element(std::size_t i, std::size_t j)
    expects (i < 3u && i == j)
    ensures (result == 7u)
{
    unsigned a[3] = {0u, 0u, 0u};
    a[i] = 7u;
    return a[j];
}

// A write at a term reaches the constant element it selects, and no other.
verified unsigned constant_after_term(std::size_t i)
    expects (i < 3u)
    ensures (result == (i == 1u ? 9u : 2u))
{
    unsigned a[3] = {1u, 2u, 3u};
    a[i] = 9u;
    return a[1];
}

// A write at a constant element is seen by a later read at a term.
verified unsigned term_after_constant(std::size_t i)
    expects (i < 3u)
    ensures (result == (i == 2u ? 5u : i + 1u))
{
    unsigned a[3] = {1u, 2u, 3u};
    a[2] = 5u;
    return a[i];
}

// The element a range-based for is at, in a loop that keeps the largest.
verified unsigned largest()
    ensures (result <= 9u)
{
    const unsigned a[4] = {3u, 9u, 4u, 1u};
    unsigned most = 0u;
    for (const unsigned x : a)
        invariant (most <= 9u)
    {
        if (x > most) {
            most = x;
        }
    }
    return most;
}

int main() {
    const std::array<unsigned, 4> a{1u, 2u, 3u, 4u};
    const unsigned b[4] = {5u, 6u, 7u, 8u};
    std::printf("%u %u %u %u %u %u\n", at_term(a, 2u), bounded_element(a, 3u), fixed_index(b, 1u), local_builtin(2u),
                local_library(1), table_cell(1u, 2u));
    std::printf("%u %u %u %u %u\n", other_term_kept(0u, 3u), same_element(1u, 1u), constant_after_term(1u),
                term_after_constant(0u), largest());
    return 0;
}
