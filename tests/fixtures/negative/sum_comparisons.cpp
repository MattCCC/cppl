// SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, FLOAT-003
#include <expected>
#include <limits>
#include <optional>
#include <variant>

verified bool nan_equal()
    ensures (result)
{
    std::variant<int, double> a = std::numeric_limits<double>::quiet_NaN();
    return a == a;
}

verified bool distinct_zeros()
    ensures (!result)
{
    std::optional<double> a = -0.0;
    return a == 0.0;
}

verified bool ignored_error()
    ensures (result)
{
    std::expected<double, double> a = std::unexpected(2.0);
    return a == std::unexpected(3.0);
}

using Nested = std::optional<std::variant<int, double>>;

verified bool same_tag(Nested a, Nested b)
    expects (a.has_value() && b.has_value())
    ensures (result)
{
    return a == b;
}

verified bool eager_fallback(std::optional<double> a, std::optional<double> b)
    expects (a.has_value())
    ensures (result == (a.value() == 1.0))
{
    return a.value_or(b.value()) == 1.0;
}
