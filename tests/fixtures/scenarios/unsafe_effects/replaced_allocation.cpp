// SPEC: UNSAFE-005, EXPR-002
// REFUSED: function 'operator new' has a symbol that is not the program's to give
// REFUSED: function 'operator delete' has a symbol that is not the program's to give
// A unit that replaces `operator new` and `operator delete` puts its own code
// into every library operation that allocates or frees.
#include <cstdlib>
#include <new>
#include <vector>

unsigned allocations = 0u;

void* operator new(std::size_t size) {
    ++allocations;
    if (void* place = std::malloc(size)) {
        return place;
    }
    throw std::bad_alloc();
}

void operator delete(void* place) noexcept {
    ++allocations;
    std::free(place);
}

void operator delete(void* place, std::size_t) noexcept {
    ++allocations;
    std::free(place);
}

// Called with `allocations` this returns at least 1.
verified unsigned growth(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned> values;
    values.push_back(1u);
    return x - before;
}
