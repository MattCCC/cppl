// SPEC: STDMODEL-001, DEFINEDBEHAVIOR-027
// A program may specialize a library template for its own type. What the
// specialization does is the program's, and nothing the library promises holds
// of it.
#include <array>
#include <limits>
#include <optional>
#include <type_traits>
#include <utility>
#include <vector>

enum class Own : unsigned { A, B };

template <class T> struct Box {
    T held;
};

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

template <class T> class std::optional<Box<T>> {
  public:
    constexpr optional() {}
    constexpr bool has_value() const {
        return true;
    }
};

template <> class std::numeric_limits<Own> {
  public:
    static constexpr bool is_specialized = true;
    static constexpr unsigned max() noexcept {
        return std::is_constant_evaluated() ? 1u : 0u;
    }
};

template <> struct std::array<Own, 2> {
    Own elements[2];
    constexpr std::size_t size() const {
        return 7u;
    }
};

template <> struct std::pair<Own, Own> {
    Own first;
    Own second;
    constexpr pair(Own a, Own b) : first(b), second(a) {}
};

template <> class std::vector<Own> {
  public:
    std::size_t size() const {
        return 7u;
    }
    bool empty() const {
        return false;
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

verified bool false_partial_specialization()
    ensures (result == false)
{
    const std::optional<Box<unsigned>> none;
    return none.has_value();
}

verified std::size_t false_array_size()
    ensures (result == 2u)
{
    const std::array<Own, 2> two{};
    return two.size();
}

verified std::size_t false_vector_size()
    ensures (result == 0u)
{
    const std::vector<Own> none;
    return none.size();
}

verified Own false_first_of_a_pair()
    ensures (result == Own::A)
{
    const std::pair<Own, Own> both(Own::A, Own::B);
    return both.first;
}

verified unsigned false_limit_of_the_compiler()
    ensures (result == 1u)
{
    return std::numeric_limits<Own>::max();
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

verified unsigned true_library_limit()
    ensures (result >= 65535u)
{
    return std::numeric_limits<unsigned>::max();
}
