// SPEC: EXCEPTCONCUR-007, EXCEPTCONCUR-008
#include <new>
#include <stdexcept>

// Constructing the message allocates, so `std::bad_alloc` may be thrown where
// the `out_of_range` was to be: by its constructor, and in place of the object
// that never came to exist. The handler of `std::bad_alloc`, which no
// `out_of_range` is, is reached on each of the two, and what it returns is not
// what the contract states.
verified unsigned replaced(unsigned value)
    ensures (result == value)
{
    try {
        if (value > 8u) {
            throw std::out_of_range("large");
        }
    } catch (const std::bad_alloc&) {
        return 2u;
    }
    return value;
}

int main() {
    return 0;
}
