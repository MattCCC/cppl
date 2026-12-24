// SPEC: STDMODEL-001
// Specializations of library classes that do not do what the library's would.
// Each function below states what the library promises and its own class breaks.
#include <array>
#include <cstddef>
#include <limits>
#include <memory>
#include <optional>
#include <utility>

enum class Own : unsigned { A, B };

template <class T> struct Box {
    T held;
};

template <> class std::optional<Own> {
  public:
    constexpr optional() {}
    constexpr explicit operator bool() const {
        return true;
    }
};

template <class T> class std::optional<Box<T>> {
  public:
    constexpr bool has_value() const {
        return true;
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

// The compiler computes 1 and the program 0.
template <> class std::numeric_limits<Own> {
  public:
    static constexpr unsigned max() noexcept {
        return __builtin_is_constant_evaluated() ? 1u : 0u;
    }
};

unsigned* watched = nullptr;

template <> struct std::default_delete<unsigned> {
    void operator()(unsigned* owned) const noexcept {
        *watched = 5u;
        delete owned;
    }
};

verified bool starts_empty()
    ensures (result == false)
{
    const std::optional<Own> none;
    return none ? true : false;
}

verified bool starts_empty_by_a_partial_one()
    ensures (result == false)
{
    const std::optional<Box<unsigned>> none{};
    return none.has_value();
}

verified std::size_t holds_two(const std::array<Own, 2>& two)
    ensures (result == 2u)
{
    return two.size();
}

verified Own keeps_the_order()
    ensures (result == Own::A)
{
    const std::pair<Own, Own> both(Own::A, Own::B);
    return both.first;
}

verified unsigned limit()
    ensures (result == 1u)
{
    return std::numeric_limits<Own>::max();
}

verified void leaves_the_rest(unsigned& rest)
    ensures (rest == old(rest))
{
    const std::unique_ptr<unsigned> owner = std::make_unique<unsigned>(1u);
    return;
}
