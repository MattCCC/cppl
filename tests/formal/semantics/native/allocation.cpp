#include "allocation.hpp"

#include <cstddef>
#include <cstdlib>
#include <new>

namespace semantics::native {

Allocations& allocations() {
    static constinit Allocations state;
    return state;
}

namespace {

void* allocate(std::size_t size) {
    Allocations& state = allocations();
    if (state.active) {
        ++state.made;
        if (state.made == state.refused)
            throw std::bad_alloc{};
    }
    void* const block = std::malloc(size == 0 ? 1 : size);
    if (block == nullptr)
        throw std::bad_alloc{};
    if (state.active)
        ++state.live;
    return block;
}

void release(void* block) noexcept {
    if (block != nullptr && allocations().active)
        --allocations().live;
    std::free(block);
}

} // namespace

} // namespace semantics::native

void* operator new(std::size_t size) {
    return semantics::native::allocate(size);
}
void* operator new[](std::size_t size) {
    return semantics::native::allocate(size);
}
void operator delete(void* block) noexcept {
    semantics::native::release(block);
}
void operator delete[](void* block) noexcept {
    semantics::native::release(block);
}
void operator delete(void* block, std::size_t) noexcept {
    semantics::native::release(block);
}
void operator delete[](void* block, std::size_t) noexcept {
    semantics::native::release(block);
}
