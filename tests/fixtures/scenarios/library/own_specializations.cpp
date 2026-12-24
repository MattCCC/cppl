// SPEC: STDMODEL-001, DEFINEDBEHAVIOR-027
// A program may specialize a library template for its own type. What the
// specialization does is the program's, and nothing the library promises holds
// of it.
#include <array>
#include <limits>
#include <optional>
#include <span>
#include <utility>

enum class Own : unsigned { A, B };

template <> class std::optional<Own> {
  public:
    constexpr optional() {}
    constexpr bool has_value() const {
        return true;
    }
    constexpr explicit operator bool() const {
        return true;
    }
};

template <> class std::numeric_limits<Own> {
  public:
    static constexpr bool is_specialized = true;
    static constexpr unsigned max() noexcept {
        return 0u;
    }
};

template <> struct std::array<Own, 2> {
    Own elements[2];
    constexpr std::size_t size() const {
        return 7u;
    }
};

verified bool false_empty_optional()
    ensures (result == false)
{
    const std::optional<Own> none;
    return none.has_value();
}

verified bool false_empty_optional_in_a_condition()
    ensures (result == false)
{
    const std::optional<Own> none;
    if (none) {
        return true;
    }
    return false;
}

verified std::size_t false_array_size()
    ensures (result == 2u)
{
    const std::array<Own, 2> two{};
    return two.size();
}

verified bool true_library_optional()
    ensures (result == false)
{
    const std::optional<unsigned> none;
    return none.has_value();
}

verified std::size_t true_library_array_size()
    ensures (result == 2u)
{
    const std::array<unsigned, 2> two{};
    return two.size();
}
