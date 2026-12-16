// SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, ARITH-008
// A std::unexpected holds its value at its own type, so an error constructed
// from it is that value converted, not the one written: 300 is 44 as an
// `unsigned char`. And a program's own `!=` decides how two payloads differ.
#include <expected>
#include <optional>
#include <variant>

enum class Shade { dark, light };
constexpr bool operator!=(Shade, Shade) {
    return false;
}

template <class T>
struct Box {
    enum class Kind { a, b };
    friend constexpr bool operator==(Kind, Kind) { return true; }
};

verified int narrowed()
    ensures (result == 300)
{
    const std::expected<int, int> e = std::unexpected<unsigned char>(300);
    return e.error();
}

verified bool compared(std::expected<int, int> e)
    expects (!e.has_value() && e.error() == 300)
    ensures (result)
{
    return e == std::unexpected<unsigned char>(300);
}

verified bool shades()
    ensures (result)
{
    const std::optional<Shade> a = Shade::dark;
    const std::optional<Shade> b = Shade::light;
    return a != b;
}

verified bool alternatives()
    ensures (result)
{
    const std::variant<Shade, int> a = Shade::dark;
    const std::variant<Shade, int> b = Shade::light;
    return a != b;
}

verified bool kinds()
    ensures (!result)
{
    const std::optional<Box<int>::Kind> a = Box<int>::Kind::a;
    const std::optional<Box<int>::Kind> b = Box<int>::Kind::b;
    return a == b;
}

int main() {
    return 0;
}
