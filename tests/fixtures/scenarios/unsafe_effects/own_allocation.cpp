// SPEC: UNSAFE-005, EXPR-002
// An allocation function of a class or an allocator of a container is code of
// the program that runs inside a library operation.
#include <cstddef>
#include <cstdlib>
#include <memory>
#include <new>
#include <vector>

extern unsigned allocations;

struct Counted {
    unsigned value = 0u;

    static void* operator new(std::size_t size) {
        ++allocations;
        if (void* place = std::malloc(size)) {
            return place;
        }
        throw std::bad_alloc();
    }

    static void operator delete(void* place) noexcept {
        ++allocations;
        std::free(place);
    }
};

template <typename T> struct Counting {
    using value_type = T;

    Counting() = default;
    template <typename U> Counting(const Counting<U>&) {}

    T* allocate(std::size_t n) {
        ++allocations;
        return static_cast<T*>(std::malloc(n * sizeof(T)));
    }

    void deallocate(T* place, std::size_t) {
        ++allocations;
        std::free(place);
    }

    friend bool operator==(const Counting&, const Counting&) {
        return true;
    }
};

unsigned allocations = 0u;

// Called with `allocations` each of these returns at least 1.
verified unsigned false_class_with_its_own_new(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    auto owner = std::make_unique<Counted>();
    return x - before;
}

verified unsigned false_vector_with_its_own_allocator(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned, Counting<unsigned>> values;
    values.push_back(1u);
    return x - before;
}

verified unsigned true_nothing_of_the_program_runs(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    std::vector<unsigned> values;
    values.push_back(1u);
    return x - before;
}
