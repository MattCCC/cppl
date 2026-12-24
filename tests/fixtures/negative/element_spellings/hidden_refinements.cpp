// A refinement of the elements or of a component that a spelling hides: an alias
// template takes it from no argument, and a pointer designates the class that
// holds its base type. Nothing would charge its predicate at a write, so each is
// refused (SPEC.md STDMODEL-020).
#include <array>
#include <utility>
#include <vector>

type Small = unsigned where (self <= 100u);

using Held = std::pair<Small, unsigned>;
using Row = std::array<Small, 4>;

template <class> using RowBy = Row;
template <class> using RowReference = Row&;
template <class> using Several = std::vector<Small>;
template <template <class> class F> using Applied = F<unsigned>;

verified void row_of_an_alias_template(RowBy<int>& row)
    ensures (true)
{
    row[0] = 200u;
}

verified void row_by_reference(RowReference<int> row)
    ensures (true)
{
    row[0] = 200u;
}

verified void several(Several<int>& values)
    expects (values.size() == 1u)
    ensures (true)
{
    values[0] = 200u;
}

verified void several_applied(Applied<Several>& values)
    expects (values.size() == 1u)
    ensures (true)
{
    values[0] = 200u;
}

verified void through_a_pointer(Held* held)
    expects (writable(held))
    ensures (true)
{
    held->first = 200u;
}

int main() {
    Row row{};
    row_of_an_alias_template(row);
    return row[0] <= 100u ? 0 : 1;
}
