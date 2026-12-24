// SPEC: STDMODEL-001, DECLCOVER-031
// Functions the program adds to namespace std, each a better match than the
// library's own of the same name. What the library promises of a call holds of
// none of these.
#include <cstddef>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

struct Pair {
    unsigned first;
    unsigned second;
};

struct Counter {
    unsigned value;
    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

namespace std {

constexpr Counter&& move(Counter& given) noexcept {
    given.value = 9u;
    return static_cast<Counter&&>(given);
}

constexpr Pair&& move(Pair& given) noexcept {
    given.first = 9u;
    return static_cast<Pair&&>(given);
}

constexpr bool operator==(const optional<unsigned>&, unsigned) {
    return true;
}

constexpr bool operator==(const pair<unsigned, unsigned>&, const pair<unsigned, unsigned>&) {
    return true;
}

template <size_t> constexpr unsigned get(const pair<unsigned, unsigned>&) {
    return 7u;
}

template <class> constexpr bool holds_alternative(const variant<unsigned, bool>&) {
    return true;
}

constexpr optional<unsigned> make_optional(unsigned) {
    return nullopt;
}

inline vector<unsigned>&& move(vector<unsigned>& given) noexcept {
    given.clear();
    return static_cast<vector<unsigned>&&>(given);
}

} // namespace std

verified unsigned moved_as_it_was()
    ensures (result == 1u)
{
    Pair held{1u, 2u};
    const Pair taken = std::move(held);
    return taken.first;
}

verified unsigned read_as_it_was()
    ensures (result == 1u)
{
    Counter held{1u};
    return std::move(held).read();
}

verified bool nothing_equals_none(const std::optional<unsigned>& held)
    expects (!held.has_value())
    ensures (result == false)
{
    return held == 3u;
}

verified bool other_pairs_differ()
    ensures (result == false)
{
    const std::pair<unsigned, unsigned> a(1u, 2u);
    const std::pair<unsigned, unsigned> b(3u, 4u);
    return a == b;
}

verified unsigned first_of(const std::pair<unsigned, unsigned>& both)
    ensures (result == both.first)
{
    return std::get<0>(both);
}

verified bool holds_a_number()
    ensures (result == true)
{
    const std::variant<unsigned, bool> held(true);
    return !std::holds_alternative<unsigned>(held);
}

verified bool made_of_a_value(unsigned given)
    ensures (result == true)
{
    const std::optional<unsigned> made = std::make_optional(given);
    return made.has_value();
}

verified std::size_t elements_stay()
    ensures (result == 1u)
{
    std::vector<unsigned> held;
    held.push_back(4u);
    const std::vector<unsigned> taken = std::move(held);
    return taken.size();
}
