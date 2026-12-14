// Context::define commits only after validation and vector growth. This
// standalone executable injects allocation failures in the real native path;
// it does not change the allocator used by production or other tests.
#include "cppl/kernel/context.hpp"

#include <cassert>
#include <cstdlib>
#include <iostream>
#include <new>
#include <type_traits>
#include <utility>

namespace k = cppl::kernel;
namespace {
std::size_t live = 0;
std::size_t remaining = 0;
bool fault = false;
void* allocate(std::size_t size) {
    if (fault) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(size == 0 ? 1 : size);
    if (!p)
        throw std::bad_alloc{};
    ++live;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(live > 0);
        --live;
        std::free(p);
    }
}
struct FailureScope {
    explicit FailureScope(std::size_t n) {
        assert(!fault);
        remaining = n;
        fault = true;
    }
    ~FailureScope() {
        fault = false;
    }
    FailureScope(const FailureScope&) = delete;
    FailureScope& operator=(const FailureScope&) = delete;
};
} // namespace
void* operator new(std::size_t size) {
    return allocate(size);
}
void* operator new[](std::size_t size) {
    return allocate(size);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    release(p);
}

int main() {
    static_assert(std::is_nothrow_move_constructible_v<k::Definition>);
    static_assert(alignof(k::Definition) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    const k::IntType i8{8, k::Signedness::Signed};
    const k::Type I{i8};
    const auto zero = k::Term::literal(i8, 0);
    const auto nominal = k::Type::value(std::string(80, 'n'), {I, k::Type::indexed(I, 3)});
    const k::Definition prototype{
        k::DefId{0xffffffffu}, std::string(80, 'd'), {nominal}, nominal, k::Term::variable(k::VarIndex{0})};
    const auto initial = live;
    std::size_t failures = 0;
    bool finished = false;
    for (std::size_t budget = 0; budget < 4096; ++budget) {
        bool succeeded = false;
        {
            k::Context context;
            assert(context.define({k::DefId{7}, "base", {}, I, zero}));
            // Make the next append require vector growth, irrespective of its
            // implementation-specific initial capacity.
            while (context.definition_count() < context.definitions().capacity()) {
                const auto n = static_cast<std::uint32_t>(context.definition_count());
                assert(n < 1000);
                assert(context.define({k::DefId{1000 + n}, "fill", {}, I, zero}));
            }
            const auto before = context.definitions();
            const auto* old = context.lookup(k::DefId{7});
            const auto baseline = live;
            {
                auto candidate = prototype;
                try {
                    FailureScope failure(budget);
                    auto result = context.define(std::move(candidate));
                    assert(result);
                    succeeded = true;
                } catch (const std::bad_alloc&) {
                    assert(!fault);
                }
            }
            assert(context.definition_count() >= before.size());
            for (std::size_t j = 0; j < before.size(); ++j) {
                const auto& a = before[j];
                const auto& b = context.definitions()[j];
                assert(a.id == b.id && a.name == b.name && a.parameters == b.parameters && a.result == b.result &&
                       a.body == b.body);
            }
            if (succeeded) {
                assert(context.definition_count() == before.size() + 1);
                const auto* committed = context.lookup(prototype.id);
                assert(committed && committed->id == prototype.id && committed->name == prototype.name &&
                       committed->parameters == prototype.parameters && committed->result == prototype.result &&
                       committed->body == prototype.body);
            } else {
                assert(context.definition_count() == before.size());
                assert(context.lookup(prototype.id) == nullptr);
                assert(context.lookup(k::DefId{7}) == old);
                assert(live == baseline);
            }
        }
        assert(live == initial);
        if (succeeded) {
            finished = true;
            break;
        }
        ++failures;
    }
    assert(finished && failures > 0);
    std::cout << "context admission: " << failures << " allocation failure prefixes; old definitions unchanged\n";
}
