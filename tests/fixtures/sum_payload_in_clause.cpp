// SPEC: STDMODEL-003, SPECEXPR-002
// A payload read owes its state where it is read, in a contract clause as in a
// body. The precondition shows the parameter engaged, so the postcondition's
// read is defined and the contract is proven; without it the read is refused
// (`negative/sum_payload_in_clause_unguarded.cpp`).
#include <optional>

verified int engaged_parameter(std::optional<int> o)
    expects (o.has_value())
    ensures (result == *o)
{
    return *o;
}
