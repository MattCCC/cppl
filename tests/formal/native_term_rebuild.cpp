// Exercise the real metadata-only reconstruction and recursive walkers. The
// raw term test deliberately includes shapes outside the logical typing domain.
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term_rebuild.hpp"

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <new>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace {
std::size_t live = 0;
std::size_t allocations = 0;
std::size_t remaining = 0;
bool fault = false;
void* allocate(std::size_t n) {
    if (fault) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++live;
    ++allocations;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(live != 0);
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

constexpr auto boolean = k::IntType{1, k::Signedness::Unsigned};
k::Term chain(unsigned tag, unsigned depth, std::uint32_t index) {
    auto t = k::Term::variable(k::VarIndex{index});
    for (unsigned i = 0; i < depth; ++i) {
        std::vector<k::Term> children;
        children.reserve(tag == 3 ? 2 : 1);
        children.push_back(std::move(t));
        if (tag == 3)
            children.push_back(k::Term::literal(boolean, 0));
        switch (tag) {
            case 0:
                t = k::Term::call(k::DefId{17}, std::move(children));
                break;
            case 1:
                t = k::Term::primitive(k::PrimOp::Not, boolean, std::move(children));
                break;
            case 2:
                t = k::Term{k::Projection{k::Type{boolean}, i, std::move(children)}};
                break;
            case 3:
                t = k::Term{k::Element{k::Type{boolean}, std::move(children)}};
                break;
            default:
                t = k::Term::float_primitive(k::FloatOp::FNeg, k::Type::floating(k::FloatFormat::Binary64),
                                             std::move(children));
                break;
        }
    }
    return t;
}

template <class Run>
std::size_t every_failure(const k::Term& input, const k::Term& original, const k::Term& expected, Run run) {
    const auto baseline = live;
    const auto before = allocations;
    {
        const auto output = run();
        assert(output == expected);
    }
    const auto count = allocations - before;
    assert(live == baseline);
    assert(input == original);
    // One vector allocation per visited composite node, with tolerance for
    // allocator implementations. The former recursive cloning is quadratic.
    assert(count <= 2 * 64 + 8);
    assert(count > 0);
    for (std::size_t budget = 0; budget < count; ++budget) {
        bool caught = false;
        try {
            FailureScope failure(budget);
            (void)run();
        } catch (const std::bad_alloc&) {
            caught = true;
        }
        assert(caught && live == baseline && input == original);
    }
    return count;
}

void normalization() {
    k::Context context;
    const auto I = k::Type{boolean};
    const auto R = k::Type::value("record", {I});
    const auto v = k::Term::variable(k::VarIndex{0});
    const auto body = k::Term::project(R, 0, v);
    assert(context.define({k::DefId{7}, "read", {R}, I, body}));
    const auto input = k::Term::call(k::DefId{7}, {v});
    k::CoreLimits limits;
    limits.max_term_depth = 2;
    limits.max_normalization_steps = 2;
    const auto output = k::normalize(context, input, limits);
    assert(output && *output == body);
    limits.max_term_depth = 1;
    assert(!k::normalize(context, input, limits));
    limits.max_term_depth = 2;
    limits.max_normalization_steps = 1;
    assert(!k::normalize(context, input, limits));
    assert(context.lookup(k::DefId{7})->body == body);
}
} // namespace
void* operator new(std::size_t n) {
    return allocate(n);
}
void* operator new[](std::size_t n) {
    return allocate(n);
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
    std::size_t tested = 0;
    for (unsigned tag = 0; tag < 5; ++tag) {
        const auto input = chain(tag, 64, 0);
        const auto original = input;
        const auto shifted = chain(tag, 64, 5);
        const auto instantiated = chain(tag, 64, 9);
        const auto arg = k::Term::variable(k::VarIndex{9});
        tested += every_failure(input, original, shifted, [&] { return k::shift(input, 5); });
        tested += every_failure(input, original, instantiated, [&] { return k::instantiate(input, arg); });
    }
    normalization();
    std::cout << "fresh term reconstruction: " << tested << " allocation failure prefixes\n";
}
