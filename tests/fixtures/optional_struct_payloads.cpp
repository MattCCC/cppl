// A struct held by std::optional, and contracts that read the payload (SPEC.md
// Annex J.3, STDMODEL-003, SPECEXPR-002).
//
// A payload is a scalar or a struct of them, which the summaries state member
// by member: a construction from a struct, from a braced list or of nothing,
// and a read of the payload into a struct, are each that struct's members
// (TRUST.md TCB-LIB-012, TCB-LIB-014). A clause reads a payload where it has
// shown the state that holds it, as `result.has_value() ==> (*result).count ==
// ...`; its refused twins in `negative/optional_payload_*.cpp` read it where
// nothing shows that. A tagged count is moved to another level, two are
// matched, summed, subtracted and compared, and an integer payload is given
// a value of another integer type, which the optional converts
// as an initialization does; nothing is checked at run time.
#include <cstdint>
#include <optional>

struct Reading {
    std::int64_t count = 0;
    int level = 0;
};

// SPEC: STDMODEL-003, SPECEXPR-002
// Constructed from a `const` reference, from a braced list and empty; read in
// the postcondition only where `has_value()` shows it held.
verified std::optional<Reading> at_level(const Reading& value, int target)
    ensures (result.has_value() ==> ((*result).level == target && target >= 0 && target <= 6 &&
                                     (target >= value.level ==> (*result).count == value.count) &&
                                     (target < value.level ==> (*result).count == value.count / 10)))
{
    if (target < 0 || target > 6 || value.level < 0 || value.level > 6) {
        return std::nullopt;
    }
    if (value.level == target) {
        return value;
    }
    if (value.count == 0) {
        return Reading{0, target};
    }
    if (target + 1 != value.level || value.count % 10 != 0) {
        return std::nullopt;
    }
    return Reading{value.count / 10, target};
}

struct Matched {
    Reading a;
    Reading b;
};

// SPEC: STDMODEL-003
// Locals initialized from a call, tested with `!`, and their payloads copied
// into the members of a reference parameter. Its two members are disjoint
// storage, where two reference parameters may be one object, and the inputs
// are stated at entry, since `out` may be the object `a` or `b` refers to
// (SPEC.md R.6; `negative/optional_payload_aliased_outputs.cpp`).
verified bool matched(const Reading& a, const Reading& b, Matched& out)
    ensures (result ==> (out.a.level == (old(a.level) > old(b.level) ? old(a.level) : old(b.level)) &&
                         out.b.level == out.a.level && out.a.count == old(a.count) && out.b.count == old(b.count)))
{
    const int target = a.level > b.level ? a.level : b.level;
    const std::optional<Reading> levelledA = at_level(a, target);
    const std::optional<Reading> levelledB = at_level(b, target);
    if (!levelledA || !levelledB) {
        return false;
    }
    out.a = *levelledA;
    out.b = *levelledB;
    return true;
}

// SPEC: STDMODEL-003, SPECEXPR-002
verified std::optional<Reading> added(const Reading& a, const Reading& b)
    ensures (result.has_value() ==>
             ((*result).level == (a.level > b.level ? a.level : b.level) && (*result).count == a.count + b.count))
{
    Matched pair;
    const bool fits = matched(a, b, pair);
    if (!fits) {
        return std::nullopt;
    }
    if (pair.a.count > 1000000000 || pair.a.count < -1000000000 || pair.b.count > 1000000000 ||
        pair.b.count < -1000000000) {
        return std::nullopt;
    }
    return Reading{pair.a.count + pair.b.count, pair.a.level};
}

// SPEC: STDMODEL-003, SPECEXPR-002
// The callee's payload, read in its postcondition, is what this one's reads.
verified std::optional<Reading> subtracted(const Reading& a, const Reading& b)
    ensures (result.has_value() ==>
             ((*result).level == (a.level > b.level ? a.level : b.level) && (*result).count == a.count - b.count))
{
    if (b.count == INT64_MIN) {
        return std::nullopt;
    }
    return added(a, Reading{-b.count, b.level});
}

// SPEC: STDMODEL-003, SPECEXPR-002
// A scalar payload read in the postcondition under its state.
verified std::optional<int> compared(const Reading& a, const Reading& b)
    ensures (result.has_value() ==> ((*result == -1 || *result == 0 || *result == 1) &&
                                     (*result == -1) == (a.count < b.count) && (*result == 0) == (a.count == b.count)))
{
    Matched pair;
    const bool fits = matched(a, b, pair);
    if (!fits) {
        return std::nullopt;
    }
    if (pair.a.count < pair.b.count) {
        return -1;
    }
    if (pair.a.count > pair.b.count) {
        return 1;
    }
    return 0;
}

// SPEC: STDMODEL-003, SPECEXPR-002
// A precondition that shows the state lets the postcondition read the payload
// of a parameter.
verified std::int64_t held_count(std::optional<Reading> o)
    expects (o.has_value())
    ensures (result == (*o).count)
{
    const Reading d = *o;
    return d.count;
}

// SPEC: STDMODEL-003
// A member of the payload read where it stands.
verified int held_level(std::optional<Reading> o)
    expects (o.has_value())
    ensures (result == (*o).level)
{
    return (*o).level;
}

// SPEC: STDMODEL-003, ARITH-008
// `return 0;` constructs the `std::int64_t` payload from an `int`, which the
// optional converts as initializing one from the other does; so do an
// assignment and `emplace`. A conversion that may not keep the value owes
// that it does (`negative/optional_payload_narrowed.cpp`).
verified std::optional<std::int64_t> zero_count(std::int64_t n)
    ensures (n == 0 ==> (result.has_value() && *result == 0))
{
    if (n == 0) {
        return 0;
    }
    return std::nullopt;
}

verified std::int64_t widened(int a, int b)
    ensures (result == static_cast<std::int64_t>(a) + static_cast<std::int64_t>(b))
{
    std::optional<std::int64_t> o;
    o = a;
    std::optional<std::int64_t> p;
    p.emplace(b);
    return *o + *p;
}

verified std::optional<int> narrowed(std::int64_t a)
    expects (a >= -1000 && a <= 1000)
    ensures (result.has_value() && *result == a)
{
    return a;
}

int main() {
    int failures = 0;
    const std::optional<Reading> same = at_level(Reading{25, 2}, 2);
    failures += same.has_value() && same->count == 25 && same->level == 2 ? 0 : 1;
    const std::optional<Reading> down = at_level(Reading{250, 3}, 2);
    failures += down.has_value() && down->count == 25 && down->level == 2 ? 0 : 1;
    failures += at_level(Reading{251, 3}, 2).has_value() ? 1 : 0;
    failures += at_level(Reading{1, 2}, 9).has_value() ? 1 : 0;
    const std::optional<Reading> sum = added(Reading{5, 1}, Reading{0, 0});
    failures += sum.has_value() && sum->count == 5 && sum->level == 1 ? 0 : 1;
    const std::optional<Reading> difference = subtracted(Reading{5, 1}, Reading{7, 1});
    failures += difference.has_value() && difference->count == -2 ? 0 : 1;
    const std::optional<int> order = compared(Reading{3, 1}, Reading{4, 1});
    failures += order.has_value() && *order == -1 ? 0 : 1;
    failures += held_count(Reading{9, 0}) == 9 ? 0 : 1;
    failures += held_level(Reading{9, 4}) == 4 ? 0 : 1;
    failures += zero_count(0).has_value() && *zero_count(0) == 0 ? 0 : 1;
    failures += zero_count(5).has_value() ? 1 : 0;
    failures += widened(2000000000, 2000000000) == 4000000000LL ? 0 : 1;
    failures += narrowed(-7).has_value() && *narrowed(-7) == -7 ? 0 : 1;
    return failures;
}
