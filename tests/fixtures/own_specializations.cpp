// SPEC: STDMODEL-001
// What the library's templates promise beside specializations the program gives:
// of an instantiation the program names, before or after the first use of it,
// everything; of a class of the program's own the program says.
#include <array>
#include <cstddef>
#include <cstdio>
#include <optional>
#include <utility>

enum class Unit : unsigned char { Celsius, Kelvin };

// C++ [namespace.std] lets a program instantiate a library template at a type
// of its own. The class is the library's.
template class std::optional<Unit>;
extern template struct std::array<Unit, 3>;

// So may it specialize one. This one has no model: it is a class like any other
// of the program's.
template <> struct std::pair<Unit, Unit> {
    static constexpr unsigned kept = 0u;
    unsigned value;
};

struct Meter {
    unsigned read;
};

// Before C++20 this is how a class says what exchanging two of its values does.
// No claim below exchanges any.
template <> inline void std::swap<Meter>(Meter& a, Meter& b) noexcept {
    const Meter held = a;
    a = b;
    b = held;
}

verified bool holds_a_unit(bool given)
    ensures (result == given)
{
    std::optional<Unit> read;
    if (given) {
        read = Unit::Kelvin;
    }
    return read.has_value();
}

verified std::size_t units_held(const std::array<Unit, 3>& read)
    ensures (result == 3u)
{
    return read.size();
}

verified unsigned second_of(std::pair<Unit, unsigned> read)
    ensures (result == read.second)
{
    return read.second;
}

verified unsigned value_of(const std::pair<Unit, Unit>& read)
    ensures (result == read.value)
{
    return read.value + std::pair<Unit, Unit>::kept;
}

verified unsigned reading_of(const Meter& meter)
    ensures (result == meter.read)
{
    return meter.read;
}

template struct std::pair<Unit, unsigned>;
template struct std::array<Unit, 3>;

int main() {
    const std::array<Unit, 3> read{Unit::Celsius, Unit::Kelvin, Unit::Kelvin};
    std::printf("%d %d %zu %u %u %u\n", holds_a_unit(true) ? 1 : 0, holds_a_unit(false) ? 1 : 0, units_held(read),
                second_of({Unit::Kelvin, 4u}), value_of({5u}), reading_of({6u}));
}
