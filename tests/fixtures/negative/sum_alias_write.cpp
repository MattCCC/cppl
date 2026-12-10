// SPEC: STDMODEL-003
// A reset through a reference is a write of what it refers to, so the payload
// read through `o` afterwards owes a state that no longer holds.
#include <optional>

verified int through_reference(int a)
    ensures (result == a)
{
    std::optional<int> o = a;
    std::optional<int>& r = o;
    r.reset();
    return *o;
}
