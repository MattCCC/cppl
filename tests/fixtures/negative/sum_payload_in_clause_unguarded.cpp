// SPEC: STDMODEL-003, SPECEXPR-002
// A payload read owes its state where it is read, in a contract clause as in a
// body: nothing here shows the parameter engaged, so the postcondition's read
// is not defined on every call. With `expects (o.has_value())` it is
// (`held_count` in fixtures/optional_struct_payloads.cpp, and
// fixtures/sum_payload_in_clause.cpp).
#include <optional>

verified int engaged_parameter(std::optional<int> o)
    ensures (result == *o)
{
    if (o.has_value()) {
        return *o;
    }
    return 0;
}
