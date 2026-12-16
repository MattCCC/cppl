// SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, DEFINEDBEHAVIOR-014
// Replacing the payload held destroys it before the new one is constructed from
// what the write is given, so a write given that payload, or a part of it, by
// reference reads it after its lifetime ended. Each function is refused where
// it is written, whatever names the payload.
#include <algorithm>
#include <expected>
#include <optional>
#include <variant>

struct Pair {
    int a;
    int b;
};

verified int emplaced(std::optional<int> given)
    expects (given.has_value())
    ensures (result == *given)
{
    std::optional<int> o = given;
    o.emplace(*o);
    return *o;
}

verified int emplaced_members(std::optional<Pair> given)
    expects (given.has_value())
    ensures (true)
{
    std::optional<Pair> o = given;
    o.emplace(o->b, o->a);
    return o->a;
}

verified int emplaced_largest(std::optional<int> given)
    expects (given.has_value())
    ensures (true)
{
    std::optional<int> o = given;
    o.emplace(std::max(*o, 3));
    return *o;
}

verified int switched(std::variant<int, long> given)
    expects (given.index() == 0)
    ensures (true)
{
    std::variant<int, long> v = given;
    v.emplace<1>(std::get<0>(v));
    return 0;
}

verified int assigned(std::variant<Pair, int> given)
    expects (given.index() == 0)
    ensures (true)
{
    std::variant<Pair, int> v = given;
    v = std::get<0>(v).a;
    return 0;
}

verified int recovered(std::expected<int, int> given)
    expects (!given.has_value())
    ensures (result == given.error())
{
    std::expected<int, int> e = given;
    e = e.error();
    return *e;
}

// The two parameters may name one optional.
verified int through_reference(std::optional<int>& to, std::optional<int>& from)
    expects (from.has_value())
    ensures (true)
{
    to.emplace(*from);
    return 0;
}

int main() {
    return 0;
}
