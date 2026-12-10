// SPEC: STDMODEL-004
// The alternative active is `int`'s, so `std::get<1>` owes a state that does
// not hold: twin of switched in sum_type_operations.cpp, without the
// assignment that makes `unsigned` active.
#include <variant>

verified unsigned switched(int a, unsigned b)
    ensures (result == b)
{
    std::variant<int, unsigned> v = a;
    return std::get<1>(v);
}
