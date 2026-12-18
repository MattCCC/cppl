// SPEC: STDMODEL-013, STDMODEL-021, STDMODEL-023, STDMODEL-027, ARITH-009
#include <cstddef>
#include <string>
#include <vector>

type Positive = unsigned where (self > 0u);

// SPEC: REFINE-019. The type of a call may still hide its predicate.
verified Positive make_positive()
    ensures (result == 1u)
{
    return 1u;
}

using Hidden = decltype(make_positive());
verified unsigned hidden_value(unsigned raw)
    ensures (result == raw)
{
    Hidden x = raw;
    return x;
}

verified std::vector<unsigned> get_data(std::size_t n)
    expects (n > 0ul)
    ensures (result.size() == n)
{
    std::vector<unsigned> data(n, 0u);
    return data;
}

verified unsigned missing_predicate()
    ensures (result > 0u)
{
    std::vector<Positive> data = get_data(1ul);
    return data[0];
}

verified std::size_t bad_call()
    ensures (result == 0ul)
{
    auto data = get_data(0ul);
    return data.size();
}

verified unsigned past_result()
    ensures (true)
{
    auto data = get_data(1ul);
    return data[1];
}

verified bool wrong_fill()
    ensures (result)
{
    std::string text(4ul, '\0');
    return text.empty();
}

verified std::size_t unused_fill(unsigned divisor)
    ensures (result == 0ul)
{
    std::string text(0ul, static_cast<char>(1u / divisor));
    return text.size();
}

verified void possible_self_assignment(std::vector<unsigned>& to, const std::vector<unsigned>& from)
    ensures (true)
{
    to = from;
}

verified void possible_string_alias(std::string& dest, const std::string& other)
    ensures (true)
{
    dest = other;
}
