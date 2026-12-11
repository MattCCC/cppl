// SPEC: TEMPLATE-001, TEMPLATE-004, COVERAGE-061, COVERAGE-070
// Each claim is one step past what C++ expands the fold or the pack to, and is
// refused at the specialization where it is false. The accepted twins are in
// fixtures/fold_expressions.cpp, under the same names.

verified unsigned sum(unsigned a, unsigned b)
    expects (a <= 1000u && b <= 1000u)
    ensures (result == a + b)
{
    return a + b;
}

// A left fold claimed to group to the right: (10 - 3) - 2 is not 10 - (3 - 2).
template <typename... Values>
verified int left_difference(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (values - ...))
{
    return (... - values);
}

// An empty && fold is true, but an empty || fold is false.
template <typename... Values>
verified bool all_small(Values... values)
    ensures (result == ((values < 100u) || ...))
{
    return ((values < 100u) && ...);
}

// The comma fold adds each element once, starting from zero.
template <typename... Values>
verified unsigned comma_total(Values... values)
    expects (((values <= 100u) && ...))
    ensures (result == (1u + ... + values))
{
    unsigned total = 0u;
    ((total += values), ...);
    return total;
}

// Each element the expansion passes owes sum's precondition.
template <typename... Values>
verified unsigned forwarded(Values... values)
    expects (((values <= 2000u) && ...))
    ensures (result == (values + ...))
{
    return sum(values...);
}

// The braced list holds the pack in order: the second element is not the first.
template <typename T, typename... Rest>
verified unsigned first_of(T first, Rest... rest)
    ensures (result == first)
{
    const unsigned all[] = {first, rest...};
    return all[1];
}

// sizeof... counts the elements of this specialization's pack.
template <typename... Values>
verified unsigned counted(Values... values)
    ensures (result == 2u)
{
    return sizeof...(values);
}

// A shift count may reach the width of `unsigned`.
template <typename... Counts>
verified unsigned shifted(Counts... counts)
    expects (((counts <= 32u) && ...))
    ensures (result == (1u << ... << counts))
{
    return (1u << ... << counts);
}

// Peeling the pack adds each element, so the sum is not the first alone.
template <typename T, typename... Rest>
verified unsigned total(T first, Rest... rest)
    expects (first <= 10u && ((rest <= 10u) && ...))
    ensures (result == first)
{
    if constexpr (sizeof...(rest) == 0) {
        return first;
    } else {
        return first + total(rest...);
    }
}

int main() {
    int failures = 0;
    failures += left_difference(10, 3, 2) == 5 ? 0 : 1;
    failures += all_small() ? 0 : 1;
    failures += comma_total(1u, 2u) == 3u ? 0 : 1;
    failures += forwarded(1u, 2u) == 3u ? 0 : 1;
    failures += first_of(2u, 5u) == 5u ? 0 : 1;
    failures += counted(1u, 2u, 3u) == 3u ? 0 : 1;
    failures += shifted(1u, 2u) == 8u ? 0 : 1;
    failures += total(1u, 2u) == 3u ? 0 : 1;
    return failures;
}
