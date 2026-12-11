// Fold expressions and pack expansions in verified function templates (SPEC.md
// 42; G.9; G.10 TEMPLATE-004).
//
// Each specialization is checked on its own, with its contract instantiated at
// its own pack. Clang expands every pack as C++ instantiates it, and the body
// and the contract are read in that expanded form: a fold is the nested
// operations with C++ grouping, `(... - v)` being `(v0 - v1) - v2`; an empty
// `&&` fold is `true`, an empty `||` fold `false` and an empty comma fold
// `void()`; an expansion in call arguments or a braced list is one argument or
// element per element of the pack; and `sizeof...` is the pack's length. Every
// expanded operation owes its own obligations, so a signed fold owes each of
// its additions, and a call through an expansion owes the callee's precondition
// of each argument. Each function is the accepted twin of a false or undefined
// claim in tests/fixtures/negative/fold_*.cpp, refused by
// tests/negative/fold_expressions.sh. `main` runs every specialization and checks
// what it computes.

#include <array>

pure unsigned add(unsigned a, unsigned b) {
    return a + b;
}

verified unsigned sum(unsigned a, unsigned b)
    expects (a <= 1000u && b <= 1000u)
    ensures (result == a + b)
{
    return a + b;
}

struct Pair {
    unsigned first;
    unsigned second;
};

// ---- folds -------------------------------------------------------------------

// A unary left fold groups to the left and a right fold to the right; each
// subtraction owes that it stays within `int`.
// SPEC: TEMPLATE-004, COVERAGE-070
template <typename... Values>
verified int left_difference(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (... - values))
{
    return (... - values);
}

template <typename... Values>
verified int right_difference(Values... values)
    expects (((values >= 0 && values <= 100) && ...))
    ensures (result == (values - ...))
{
    return (values - ...);
}

// A binary fold starts from its initial value, which is all an empty pack
// leaves.
template <typename... Values>
verified int signed_total(Values... values)
    expects (((values >= -1000 && values <= 1000) && ...))
    ensures (result == (values + ... + 0))
{
    return (values + ... + 0);
}

// An empty `&&` fold is `true` and an empty `||` fold `false`.
template <typename... Values>
verified bool all_small(Values... values)
    ensures (result == ((values < 100u) && ...))
{
    return ((values < 100u) && ...);
}

template <typename... Values>
verified bool any_zero(Values... values)
    ensures (result == ((values == 0u) || ...))
{
    return ((values == 0u) || ...);
}

// A fold that is a whole `if` condition.
template <typename... Values>
verified unsigned all_positive(Values... values)
    ensures (result == 1u || result == 0u)
{
    if (((values > 0u) && ...)) {
        return 1u;
    }
    return 0u;
}

// Each shift owes its count.
template <typename... Counts>
verified unsigned shifted(Counts... counts)
    expects (((counts < 4u) && ...))
    ensures (result == (1u << ... << counts))
{
    return (1u << ... << counts);
}

// A pack of constants, and a pack of references.
template <unsigned... Ns>
verified unsigned constants()
    ensures (result == (Ns + ... + 0u))
{
    return (Ns + ... + 0u);
}

template <typename... Values>
verified unsigned by_reference(const Values&... values)
    expects (((values <= 10u) && ...))
    ensures (result == (0u + ... + values))
{
    return (0u + ... + values);
}

// ---- comma folds ---------------------------------------------------------------

// A comma fold runs each operand in turn as a statement of its own.
template <typename... Values>
verified unsigned comma_total(Values... values)
    expects (((values <= 100u) && ...))
    ensures (result == (0u + ... + values))
{
    unsigned total = 0u;
    ((total += values), ...);
    return total;
}

// A comma fold whose value is used yields its last operand: here the count
// after every addition.
template <typename T, typename... Rest>
verified unsigned running_total(T first, Rest... rest)
    expects (first <= 100u && ((rest <= 100u) && ...))
    ensures (result == (first + ... + rest))
{
    unsigned count = first;
    return ((count += rest), ...);
}

verified void consume(unsigned value)
    expects (value <= 10u)
{}

template <typename... Values>
verified void consume_all(Values... values)
    expects (((values <= 10u) && ...))
{
    (consume(values), ...);
}

template <unsigned First, unsigned... Rest>
verified unsigned largest()
    ensures (result >= First)
{
    unsigned best = First;
    ((best = Rest > best ? Rest : best), ...);
    return best;
}

// A comma fold in a loop body, and folds in its invariant.
template <typename... Values>
verified unsigned loop_total(Values... values)
    expects (((values <= 10u) && ...))
    ensures (result == 3u * (0u + ... + values))
{
    unsigned total = 0u;
    for (unsigned round = 0u; round < 3u; ++round)
        invariant (round <= 3u && total == round * (0u + ... + values))
        decreases (3u - round)
    {
        ((total += values), ...);
    }
    return total;
}

// ---- pack expansions -----------------------------------------------------------

// In call arguments, each argument owes the callee's precondition.
// SPEC: TEMPLATE-001, COVERAGE-061
template <typename... Values>
verified unsigned forwarded(Values... values)
    expects (((values <= 1000u) && ...))
    ensures (result == (values + ...))
{
    return sum(values...);
}

template <typename... Values>
verified unsigned doubled(Values... values)
    expects (((values <= 100u) && ...))
    ensures (result == ((values * 2u) + ...))
{
    return sum((values * 2u)...);
}

// In a contract, through a pure function.
template <typename... Values>
verified unsigned through_pure(Values... values)
    ensures (result == add(values...))
{
    return add(values...);
}

// In braced lists: of an array, of a record and of a std::array.
template <typename T, typename... Rest>
verified unsigned first_of(T first, Rest... rest)
    ensures (result == first)
{
    const unsigned all[] = {first, rest...};
    return all[0];
}

template <typename T, typename... Rest>
verified Pair make(T first, Rest... rest)
    ensures (result.first == first)
{
    return {first, rest...};
}

template <typename... Values>
verified unsigned from_array(Values... values)
    expects (((values <= 10u) && ...))
    ensures (result <= 10u)
{
    const std::array<unsigned, sizeof...(Values)> all{values...};
    return all[0];
}

// `sizeof...` is the pack's length.
template <typename... Values>
verified unsigned counted(Values... values)
    ensures (result == sizeof...(Values))
{
    return sizeof...(values);
}

// A pack peeled one element at a time: each call is to another specialization.
template <typename T, typename... Rest>
verified unsigned total(T first, Rest... rest)
    expects (first <= 10u && ((rest <= 10u) && ...))
    ensures (result == (first + ... + rest))
{
    if constexpr (sizeof...(rest) == 0) {
        return first;
    } else {
        return first + total(rest...);
    }
}

int main() {
    int failures = 0;
    const auto check = [&failures](bool holds) {
        failures += holds ? 0 : 1;
    };
    check(left_difference(10, 3, 2) == 5);
    check(right_difference(10, 3, 2) == 9);
    check(signed_total(-5, 3) == -2);
    check(signed_total() == 0);
    check(all_small(1u, 2u));
    check(all_small());
    check(!any_zero());
    check(any_zero(1u, 0u));
    check(all_positive(1u, 2u) == 1u);
    check(all_positive() == 1u);
    check(shifted(1u, 2u) == 8u);
    check(constants<1u, 2u, 3u>() == 6u);
    check(constants<>() == 0u);
    check(by_reference(1u, 2u) == 3u);
    check(comma_total(1u, 2u, 3u) == 6u);
    check(comma_total() == 0u);
    check(running_total(1u, 2u, 3u) == 6u);
    consume_all(1u, 2u);
    consume_all();
    check(largest<3u, 9u, 4u>() == 9u);
    check(loop_total(1u, 2u) == 9u);
    check(forwarded(1u, 2u) == 3u);
    check(doubled(1u, 2u) == 6u);
    check(through_pure(1u, 2u) == 3u);
    check(first_of(2u, 5u) == 2u);
    check(make(1u, 2u).second == 2u);
    check(from_array(3u, 4u) == 3u);
    check(counted(1u, 2u, 3u) == 3u);
    check(counted() == 0u);
    check(total(1u, 2u, 3u) == 6u);
    return failures;
}
