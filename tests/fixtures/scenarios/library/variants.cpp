// A `std::variant` holds the alternative written last. Reading another one
// throws from `std::get` and is null from `std::get_if`, and alternatives of one
// type are told apart by their index.
//
// SPEC: STDMODEL-004, STDOBL-020, DEFINEDBEHAVIOR-018, CASE-001
#include <utility>
#include <variant>

namespace variants {

using Number = std::variant<unsigned, int>;
using Twin = std::variant<unsigned, unsigned>;

verified unsigned true_holds_the_first(unsigned n)
    ensures (result == n)
{
    const Number held(n);
    return std::get<0>(held);
}

verified unsigned true_index_of_the_second(int n)
    ensures (result == 1u)
{
    const Number held(n);
    return static_cast<unsigned>(held.index());
}

verified unsigned false_index_of_the_first(int n)
    ensures (result == 0u)
{
    const Number held(n);
    return static_cast<unsigned>(held.index());
}

verified unsigned false_reads_the_other_one(int n)
    ensures (result == result)
{
    const Number held(n);
    return std::get<0>(held);
}

verified unsigned true_asks_first(Number held)
    ensures (held.index() == 0u || result == 9u)
{
    if (held.index() == 0u) {
        return std::get<0>(held);
    }
    return 9u;
}

verified unsigned false_asks_for_the_wrong_one(Number held)
    ensures (result == result)
{
    if (held.index() == 1u) {
        return std::get<0>(held);
    }
    return 9u;
}

verified unsigned true_same_type_told_apart(unsigned n)
    ensures (result == 1u)
{
    const Twin held(std::in_place_index<1>, n);
    return static_cast<unsigned>(held.index());
}

verified unsigned false_same_type_is_the_same(unsigned n)
    ensures (result == n)
{
    const Twin held(std::in_place_index<1>, n);
    return std::get<0>(held);
}

verified unsigned true_assignment_changes_the_alternative(unsigned n)
    ensures (result == 1u)
{
    Number held(n);
    held = -3;
    return static_cast<unsigned>(held.index());
}

verified unsigned false_reads_the_old_alternative(unsigned n)
    ensures (result == n)
{
    Number held(n);
    held = -3;
    return std::get<0>(held);
}

verified unsigned true_starts_with_the_first()
    ensures (result == 0u)
{
    const Number held;
    return std::get<0>(held);
}

verified bool true_other_alternatives_differ()
    ensures (!result)
{
    const Number a(1u);
    const Number b(1);
    return a == b;
}

} // namespace variants
