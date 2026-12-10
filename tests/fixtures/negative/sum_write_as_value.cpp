// SPEC: STDMODEL-003
// `emplace` writes its object, which is modeled only as a statement of its
// own, where the new state is established; its result read as a value is
// refused.
#include <optional>

verified int emplaced(int a)
    ensures (result == a)
{
    std::optional<int> o;
    int x = o.emplace(a);
    return x;
}
