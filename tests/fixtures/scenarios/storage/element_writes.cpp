// Two elements written under indices no one knows by number are one element
// exactly where the indices are equal: a write to the other keeps the first,
// and a write to the same one replaces it.

#include <array>
#include <cstddef>

verified int true_another_element_is_kept(std::size_t i, std::size_t j)
    expects (i < 4 && j < 4 && i != j)
    ensures (result == 1)
{
    std::array<int, 4> a{0, 0, 0, 0};
    a[i] = 1;
    a[j] = 2;
    return a[i];
}

verified int true_the_same_element_is_replaced(std::size_t i, std::size_t j)
    expects (i < 4 && j < 4 && i == j)
    ensures (result == 2)
{
    std::array<int, 4> a{0, 0, 0, 0};
    a[i] = 1;
    a[j] = 2;
    return a[i];
}

verified int false_any_element_is_kept(std::size_t i, std::size_t j)
    expects (i < 4 && j < 4)
    ensures (result == 1)
{
    std::array<int, 4> a{0, 0, 0, 0};
    a[i] = 1;
    a[j] = 2;
    return a[i];
}

verified int false_any_element_is_replaced(std::size_t i, std::size_t j)
    expects (i < 4 && j < 4)
    ensures (result == 2)
{
    std::array<int, 4> a{0, 0, 0, 0};
    a[i] = 1;
    a[j] = 2;
    return a[i];
}
