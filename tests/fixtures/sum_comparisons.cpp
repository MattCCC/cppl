// SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, FLOAT-003, ERASE-003
#include <cmath>
#include <expected>
#include <limits>
#include <optional>
#include <variant>

using Maybe = std::optional<double>;
using Choice = std::variant<int, double>;
using Answer = std::expected<double, double>;

verified bool reset_value(Maybe a)
    expects (a.has_value())
    ensures (!result)
{
    a.reset();
    return a.has_value();
}

verified bool same_zero()
    ensures (result)
{
    Maybe a = -0.0;
    Maybe b = 0.0;
    return a == b && a == 0.0;
}

verified bool variant_nan()
    ensures (!result)
{
    Choice a = std::numeric_limits<double>::quiet_NaN();
    return a == a;
}

verified bool check_value(Maybe a)
    ensures (result == (a.value_or(0.0) == 1.0))
{
    return a.value_or(0.0) == 1.0;
}

verified bool error_zero()
    ensures (result)
{
    Answer a = std::unexpected(-0.0);
    Answer b = std::unexpected(0.0);
    return a == b && a == std::unexpected(0.0);
}

verified bool check_error(Answer a)
    ensures (result == std::isnan(a.error_or(0.0)))
{
    return std::isnan(a.error_or(0.0));
}

using Nested = std::optional<std::variant<int, double>>;

verified bool nested(Nested a, Nested b)
    ensures (result == (a == b))
{
    return a == b;
}

int main() {
    if (reset_value(1.0))
        return 2;
    const auto nan = std::numeric_limits<double>::quiet_NaN();
    return same_zero() && !variant_nan() && check_value(1.0) && !check_value(std::nullopt) && error_zero() &&
                   check_error(std::unexpected(nan)) && !check_error(1.0) && nested(Choice{1}, Choice{1}) &&
                   !nested(Choice{1.0}, Choice{1}) && !nested(Choice{nan}, Choice{nan})
               ? 0
               : 1;
}
