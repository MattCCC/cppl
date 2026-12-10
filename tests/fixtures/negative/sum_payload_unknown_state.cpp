// SPEC: STDMODEL-003
// `*o` owes the engaged state, and nothing here establishes it: twin of
// engaged_parameter in sum_type_operations.cpp, without its precondition.
#include <optional>

verified int engaged_parameter(std::optional<int> o)
    ensures (o.has_value())
{
    return *o;
}
