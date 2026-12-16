// SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-008
// Making a standard exception from text allocates, so `std::bad_alloc` may be
// thrown in its place and pass the handler of the class the `throw` names: the
// claim that this function never returns 2 is false.
#include <stdexcept>

verified unsigned handled(unsigned value)
    ensures (result == value || result == 1u)
{
    try {
        if (value > 8u) {
            throw std::out_of_range("large");
        }
    } catch (const std::out_of_range&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return value;
}

int main() {
    return handled(9u) == 1u ? 0 : 1;
}
