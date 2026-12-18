// Operations of std::optional and std::variant in verified bodies (SPEC.md
// Annex J.3, J.4, STDMODEL-003, STDMODEL-004).
//
// A value of either is one modeled value: projection 0 is its state, each later
// projection a payload. Observing the state is a projection. Reading a payload
// owes its state where the path reads it, and is what the trusted `get` summary
// states. A construction, an assignment, `emplace` and `reset` each establish a
// new version of the value, stated by the `emplace` or `reset` summary, so what
// was known of the payload before no longer describes it (TRUST.md TCB-LIB-012
// to TCB-LIB-014). Each function here is one step inside the boundary its
// refused counterpart in `negative/sum_*.cpp` crosses, and nothing is checked at
// run time: the program keeps every operation exactly as written.
#include <optional>
#include <variant>
#include <vector>

// SPEC: STDMODEL-003
// A payload established by construction is the one read back.
verified int engaged(int a)
    ensures (result == a)
{
    std::optional<int> o = a;
    return *o;
}

// SPEC: STDMODEL-003
// An assignment replaces the payload: the value read is the new one, and the
// one it replaced is not (`negative/sum_payload_after_reset.cpp`).
verified int rewritten(int a, int b)
    ensures (result == b)
{
    std::optional<int> o = a;
    o = b;
    return o.value();
}

// SPEC: STDMODEL-003
// `reset()` leaves nothing, which the state observation sees.
verified bool cleared(int a)
    ensures (result == false)
{
    std::optional<int> o = a;
    o.reset();
    return o.has_value();
}

// SPEC: STDMODEL-003
// An empty optional made to hold a payload by `emplace`, and one made empty by
// assigning `std::nullopt`, read through the contextual conversion to bool.
verified int emplaced(int a)
    ensures (result == a)
{
    std::optional<int> o;
    o.emplace(a);
    std::optional<int> p = a;
    p = std::nullopt;
    if (p) {
        return 0;
    }
    return *o;
}

// SPEC: STDMODEL-003
// The precondition supplies the state the payload read owes.
verified int engaged_parameter(std::optional<int> o)
    expects (o.has_value())
    ensures (o.has_value())
{
    return *o;
}

// SPEC: STDMODEL-003
// A write through a reference parameter is the caller's value afterwards, and
// a caller reads the payload its postcondition states.
verified void fill(std::optional<int>& o, int a)
    ensures (o.has_value())
{
    o = a;
}

verified int filled(int a)
    ensures (result == 1)
{
    std::optional<int> o;
    fill(o, a);
    if (*o == a || *o != a) {
        return 1;
    }
    return 1;
}

// SPEC: STDMODEL-003, CASE-020
// A split reads the version the write established: the payload is known.
verified int split_after_write(int a)
    ensures (result == a)
{
    std::optional<int> o;
    o = a;
    cases o {
        some(x) => {
        }

        none => {
        }
    }
    return *o;
}

// SPEC: STDMODEL-004
// Assignment of exactly one alternative's type changes the active alternative;
// `std::get<1>` reads it once it is active.
verified unsigned switched(int a, unsigned b)
    ensures (result == b)
{
    std::variant<int, unsigned> v = a;
    v = b;
    return std::get<1>(v);
}

// SPEC: STDMODEL-004
// `emplace<T>` makes `T`'s alternative active, which `index()` observes.
verified unsigned long long switched_index(int a)
    ensures (result == 1ull)
{
    std::variant<int, unsigned> v = a;
    v.emplace<unsigned>(3u);
    return v.index();
}

// SPEC: STDMODEL-004, STDOBL-020
using Repeated = std::variant<int, int>;
using Qualified = const int;
constexpr unsigned last_slot = 1u;

verified bool qualified_tag(int a)
    ensures (result)
{
    const std::variant<int, Qualified> v(std::in_place_type<Qualified>, a);
    return std::holds_alternative<Qualified>(v) && v.index() == 1;
}

verified int qualified_alternative(std::variant<int, const int> v, int a)
    ensures (result == a)
{
    v.emplace<const int>(a);
    return std::get<const int>(v);
}

verified int repeated(Repeated v, int a)
    ensures (result == a)
{
    v.emplace<1>(a);
    return std::get<1>(v);
}

verified int repeated_first(int a)
    ensures (result == a)
{
    Repeated v(std::in_place_index<1>, 3);
    v.emplace<last_slot - 1>(a);
    return std::get<0>(v);
}

verified bool repeated_state(Repeated v, int a)
    ensures (result)
{
    v.emplace<last_slot>(a);
    return v.index() == 1;
}

verified int repeated_write(Repeated& v, int a)
    ensures (v.index() == 1 && std::get<1>(v) == a && result == a)
{
    v.emplace<1>(0);
    std::get<1>(v) = a;
    return std::get<1>(v);
}

// SPEC: STDMODEL-004
// `std::get<T>` and `std::holds_alternative<T>` name the alternative by type.
verified int by_type(int a)
    ensures (result == a)
{
    std::variant<int, unsigned> v = a;
    if (!std::holds_alternative<int>(v)) {
        return 0;
    }
    return std::get<int>(v);
}

// SPEC: STDMODEL-004
// A default-constructed variant holds its first alternative, value-initialized.
verified int first_alternative()
    ensures (result == 0)
{
    std::variant<int, unsigned> v;
    return std::get<0>(v);
}

// SPEC: STDMODEL-003, CLASS-020
// Destroying a payload that runs no destructor of the program's changes
// nothing else. Twin of `negative/sum_payload_destroyed.cpp`.
struct Level {
    unsigned held;
    unsigned spare;
};

verified unsigned emptied(std::optional<Level>& level, std::optional<std::vector<unsigned>>& row, unsigned x)
    ensures (result == x)
{
    level.reset();
    row = std::nullopt;
    return x;
}

int main() {
    std::optional<Level> level = Level{1u, 2u};
    std::optional<std::vector<unsigned>> row = std::vector<unsigned>{1u};
    std::optional<int> held = 4;
    int failures = 0;
    failures += engaged(3) == 3 ? 0 : 1;
    failures += rewritten(3, 5) == 5 ? 0 : 1;
    failures += cleared(3) ? 1 : 0;
    failures += emplaced(6) == 6 ? 0 : 1;
    failures += engaged_parameter(held) == 4 ? 0 : 1;
    failures += filled(7) == 1 ? 0 : 1;
    failures += split_after_write(8) == 8 ? 0 : 1;
    failures += switched(1, 9u) == 9u ? 0 : 1;
    failures += switched_index(1) == 1ull ? 0 : 1;
    failures += qualified_tag(0) ? 0 : 1;
    failures += qualified_alternative({}, 33) == 33 ? 0 : 1;
    failures += repeated(Repeated{std::in_place_index<0>, 2}, 12) == 12 ? 0 : 1;
    failures += repeated_first(-1) == -1 ? 0 : 1;
    failures += repeated_state(Repeated{}, 4) ? 0 : 1;
    Repeated slots{};
    failures += repeated_write(slots, -7) == -7 && std::get<1>(slots) == -7 ? 0 : 1;
    failures += by_type(10) == 10 ? 0 : 1;
    failures += first_alternative() == 0 ? 0 : 1;
    failures += emptied(level, row, 7u) == 7u && !level.has_value() && !row.has_value() ? 0 : 1;
    return failures;
}
