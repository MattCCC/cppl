// SPEC: STDMODEL-003
// What is known of `o` after the call is the callee's postcondition, which says
// it holds nothing: the payload read owes a state that does not hold. Twin of
// filled in sum_type_operations.cpp.
#include <optional>

verified void clear(std::optional<int>& o)
    ensures (!o.has_value())
{
    o.reset();
}

verified int filled(int a)
    ensures (result == a)
{
    std::optional<int> o = a;
    clear(o);
    return *o;
}
