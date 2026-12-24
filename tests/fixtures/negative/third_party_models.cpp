// SPEC: STDMODEL-001
// A third party specializes classes the library has models of for types of its
// own, `third_party/models.hpp`. No model speaks of them.
#include "models.hpp"

verified bool full()
    ensures (result == false)
{
    const std::optional<library::Unit> none;
    return none.has_value();
}

verified bool partial()
    ensures (result == false)
{
    const std::optional<library::Box<unsigned>> none;
    return none.has_value();
}

verified std::size_t sized(const std::array<library::Unit, 2>& two)
    ensures (result == 2u)
{
    return two.size();
}
