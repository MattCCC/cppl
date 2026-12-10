// SPEC: STDMODEL-003
// The value a reference parameter is left holding is the one the body's last
// write established, not the one it claims: twin of fill in
// sum_type_operations.cpp.
#include <optional>

verified void fill(std::optional<int>& o, int a)
    ensures (o.has_value())
{
    o = a;
    o.reset();
}
