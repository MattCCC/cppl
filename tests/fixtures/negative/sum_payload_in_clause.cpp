// SPEC: STDMODEL-003
// A payload read owes its state where it is read; a contract clause states
// the state it relies on instead, so a payload read in one is refused.
#include <optional>

verified int engaged_parameter(std::optional<int> o)
    expects (o.has_value())
    ensures (result == *o)
{
    return *o;
}
