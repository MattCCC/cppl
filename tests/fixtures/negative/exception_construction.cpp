// SPEC: EXCEPTCONCUR-007, EXCEPTCONCUR-008
#include <exception>
#include <new>
#include <stdexcept>

struct NotFound {};

// Constructing the message can throw before the out_of_range exists.
verified unsigned handled(unsigned value)
    ensures (result == value || result == 1u)
{
    try {
        if (value > 8u) {
            throw std::out_of_range("large");
        }
    } catch (const NotFound&) {
        return 2u;
    } catch (const std::logic_error&) {
        return 1u;
    } catch (const std::bad_alloc&) {
        return 1u;
    }
    return value;
}

verified unsigned copied()
    ensures (result == 1u)
{
    try {
        throw std::out_of_range("large");
    } catch (std::out_of_range error) {
        return error.what()[0] == 'l' ? 1u : 2u;
    }
}

// The first matching handler wins even if a later handler matches a base.
verified unsigned ordered()
    ensures (result == 1u)
{
    try {
        throw std::bad_alloc();
    } catch (const std::bad_alloc&) {
        return 2u;
    } catch (const std::exception&) {
        return 1u;
    }
}

int main() {
    return 0;
}
