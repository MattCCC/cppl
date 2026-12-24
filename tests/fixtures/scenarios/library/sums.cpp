// SPEC: STDMODEL-003, STDMODEL-004, CASE-001
// Optionals, variants and expected values in each of their states.
#include <expected>
#include <optional>
#include <variant>

verified unsigned true_value_when_present()
    ensures (result == 4u)
{
    const std::optional<unsigned> o = 4u;
    return *o;
}

verified unsigned false_value_when_absent()
    ensures (true)
{
    const std::optional<unsigned> o;
    return *o;
}

verified unsigned false_value_of_any_optional(const std::optional<unsigned>& o)
    ensures (true)
{
    return *o;
}

verified unsigned true_value_after_a_test(const std::optional<unsigned>& o)
    ensures (!o.has_value() || result == *o)
{
    if (o.has_value()) {
        return *o;
    }
    return 0u;
}

verified unsigned true_value_or(const std::optional<unsigned>& o)
    ensures (o.has_value() || result == 7u)
{
    return o.value_or(7u);
}

verified bool true_reset()
    ensures (result == false)
{
    std::optional<unsigned> o = 4u;
    o.reset();
    return o.has_value();
}

// `false` is a value, so an optional that holds it is not empty.
verified bool true_optional_of_false()
    ensures (result == true)
{
    const std::optional<bool> o = false;
    return o.has_value();
}

verified bool false_optional_of_false_is_empty()
    ensures (result == false)
{
    const std::optional<bool> o = false;
    return static_cast<bool>(o);
}

verified bool true_nothing_is_less_than_a_value()
    ensures (result == true)
{
    const std::optional<unsigned> none;
    const std::optional<unsigned> zero = 0u;
    return none < zero;
}

verified std::size_t true_first_alternative_by_default()
    ensures (result == 0u)
{
    const std::variant<unsigned, bool> v;
    return v.index();
}

verified std::size_t true_alternative_of_the_value()
    ensures (result == 1u)
{
    const std::variant<unsigned, bool> v = true;
    return v.index();
}

verified unsigned false_other_alternative()
    ensures (true)
{
    const std::variant<unsigned, bool> v = true;
    return std::get<0>(v);
}

verified bool true_holds_alternative()
    ensures (result == true)
{
    const std::variant<unsigned, bool> v = 5u;
    return std::holds_alternative<unsigned>(v);
}

verified bool true_expected_error()
    ensures (result == false)
{
    const std::expected<unsigned, int> e = std::unexpected(5);
    return e.has_value();
}

verified int true_expected_error_value()
    ensures (result == 5)
{
    const std::expected<unsigned, int> e = std::unexpected(5);
    return e.error();
}

verified unsigned false_expected_value_of_an_error()
    ensures (true)
{
    const std::expected<unsigned, int> e = std::unexpected(5);
    return *e;
}

verified int false_expected_error_of_a_value()
    ensures (true)
{
    const std::expected<unsigned, int> e = 5u;
    return e.error();
}
