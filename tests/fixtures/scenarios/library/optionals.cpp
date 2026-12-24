// An empty `std::optional` has no value to read, `value_or` reads one only where
// it is there, and an assignment, `reset` and `emplace` decide what is held.
//
// SPEC: STDMODEL-003, STDOBL-019, DEFINEDBEHAVIOR-027
#include <optional>

namespace optionals {

verified unsigned true_reads_what_it_holds(unsigned n)
    ensures (result == n)
{
    const std::optional<unsigned> held(n);
    return *held;
}

verified unsigned false_reads_an_empty_one()
    ensures (result == result)
{
    const std::optional<unsigned> held;
    return *held;
}

verified unsigned false_reads_without_asking(std::optional<unsigned> held)
    ensures (result == result)
{
    return *held;
}

verified unsigned true_asks_first(std::optional<unsigned> held)
    ensures (held.has_value() || result == 9u)
{
    if (held) {
        return *held;
    }
    return 9u;
}

verified unsigned false_asks_the_wrong_way(std::optional<unsigned> held)
    ensures (result == result)
{
    if (!held) {
        return *held;
    }
    return 9u;
}

verified unsigned true_value_or(std::optional<unsigned> held)
    expects (!held.has_value())
    ensures (result == 4u)
{
    return held.value_or(4u);
}

verified unsigned false_value_or_ignores_the_value(std::optional<unsigned> held)
    ensures (result == 4u)
{
    return held.value_or(4u);
}

verified bool true_reset_empties(unsigned n)
    ensures (!result)
{
    std::optional<unsigned> held(n);
    held.reset();
    return held.has_value();
}

verified unsigned false_reads_after_reset(unsigned n)
    ensures (result == n)
{
    std::optional<unsigned> held(n);
    held.reset();
    return *held;
}

verified unsigned true_emplace_replaces(unsigned n)
    ensures (result == n)
{
    std::optional<unsigned> held(3u);
    held.emplace(n);
    return *held;
}

verified unsigned true_assignment_fills(unsigned n)
    ensures (result == n)
{
    std::optional<unsigned> held;
    held = n;
    return *held;
}

verified bool true_assignment_of_nothing_empties(unsigned n)
    ensures (!result)
{
    std::optional<unsigned> held(n);
    held = std::nullopt;
    return held.has_value();
}

// Holding zero is not being empty.
verified bool true_zero_is_a_value()
    ensures (result)
{
    const std::optional<unsigned> held(0u);
    return held.has_value();
}

verified bool false_zero_is_nothing()
    ensures (!result)
{
    const std::optional<unsigned> held(0u);
    return held.has_value();
}

// A write through the value stays in the optional, a copy of it is apart.
verified unsigned true_write_through(unsigned n)
    ensures (result == 5u)
{
    std::optional<unsigned> held(n);
    *held = 5u;
    return *held;
}

verified unsigned true_copy_is_apart(unsigned n)
    ensures (result == n)
{
    const std::optional<unsigned> held(n);
    std::optional<unsigned> copy = held;
    copy = 5u;
    return *held;
}

verified unsigned false_copy_writes_the_first(unsigned n)
    expects (n != 5u)
    ensures (result == 5u)
{
    const std::optional<unsigned> held(n);
    std::optional<unsigned> copy = held;
    copy = 5u;
    return *held;
}

verified bool true_empty_ones_are_equal()
    ensures (result)
{
    const std::optional<unsigned> a;
    const std::optional<unsigned> b;
    return a == b;
}

verified bool true_compares_with_a_value(unsigned n)
    ensures (result)
{
    const std::optional<unsigned> held(n);
    return held == n;
}

} // namespace optionals
