// SPEC: STORAGE-005, STORAGE-010, STDMODEL-011
// The refused twins of `../element_values.cpp`: an element at a term is the one
// its index selects and no other, a write at a term reaches the element it
// selects whatever term reads it, and selecting among the tracked elements
// never stands in for the bound the index owes.
#include <array>
#include <cstddef>

verified unsigned first_for_any(const std::array<unsigned, 4>& a, std::size_t i)
    expects (i < 4u)
    ensures (result == a[0])
{
    return a[i];
}

verified unsigned smallest_claimed(std::size_t i)
    expects (i < 3u)
    ensures (result >= 2u)
{
    const unsigned a[3] = {1u, 2u, 3u};
    return a[i];
}

verified unsigned write_unseen(std::size_t i, std::size_t j)
    expects (i < 4u && j < 4u)
    ensures (result == j + 1u)
{
    std::array<unsigned, 4> a{1u, 2u, 3u, 4u};
    a[i] = 7u;
    return a[j];
}

verified unsigned write_everywhere(std::size_t i, std::size_t j)
    expects (i < 3u && j < 3u)
    ensures (result == 7u)
{
    unsigned a[3] = {0u, 0u, 0u};
    a[i] = 7u;
    return a[j];
}

verified unsigned constant_untouched(std::size_t i)
    expects (i < 3u)
    ensures (result == 2u)
{
    unsigned a[3] = {1u, 2u, 3u};
    a[i] = 9u;
    return a[1];
}

verified unsigned swapped_cell(std::size_t i, std::size_t j)
    expects (i < 2u && j < 3u)
    ensures (result == 3u * j + i + 1u)
{
    const unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    return table[i][j];
}

// Past the end the last element is no answer: the bound is owed.
verified unsigned last_past_end(std::size_t i)
    expects (i >= 2u)
    ensures (result == 3u)
{
    const unsigned a[3] = {1u, 2u, 3u};
    return a[i];
}

// Another reference may designate the array: the write through it reaches
// every element.
verified unsigned through_other(std::array<unsigned, 4>& a, std::array<unsigned, 4>& b, std::size_t i)
    expects (i < 4u && a[0] == 1u && a[1] == 1u && a[2] == 1u && a[3] == 1u)
    ensures (result == 1u)
{
    b[i] = 2u;
    return a[i];
}
