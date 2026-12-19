// SPEC: SOUND-001 DEP-007 TERMINATION-002
// Isolate replacement allocation functions from every other test executable.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <cstdlib>
#include <new>

namespace {
namespace k = cppl::kernel;
using T = k::Term;
using P = k::Proposition;

struct AllocationState {
    std::size_t budget = 0;
    std::size_t live = 0;
    bool active = false;
};
AllocationState& state() noexcept {
    static thread_local AllocationState current;
    return current;
}
struct Inject {
    explicit Inject(std::size_t n) {
        state().budget = n;
        state().active = true;
    }
    ~Inject() {
        state().active = false;
    }
    Inject(const Inject&) = delete;
    Inject& operator=(const Inject&) = delete;
};
void* allocate(std::size_t n) {
    if (state().active) {
        if (state().budget == 0)
            throw std::bad_alloc{};
        --state().budget;
    }
    // The replacement new cannot allocate via itself. The corresponding
    // delete overloads all return this block to the C allocator in release.
    // NOLINTNEXTLINE(cppcoreguidelines-no-malloc,cppcoreguidelines-owning-memory)
    auto* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++state().live;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        --state().live;
        // Paired with allocate in this single-threaded test executable.
        // NOLINTNEXTLINE(cppcoreguidelines-no-malloc,cppcoreguidelines-owning-memory)
        std::free(p);
    }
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

CPPL_TEST(derived_builders_unwind_at_each_allocation) {
    const k::Type z{k::kMathInteger};
    const auto one = T::literal(k::kMathInteger, 1);
    const auto self = T::variable(k::VarIndex{0});
    const auto idx = T::variable(k::VarIndex{1});
    const k::RecursiveDefinition recurrence{
        {z}, z, self, T::primitive(k::PrimOp::AddWrap, k::kMathInteger, {self, idx})};
    const auto predicate = P::for_all(z, P::equality(z, T::variable(k::VarIndex{2}), idx));
    const std::array parameters{z, z};
    const std::array indices{T::call(k::DefId{0}, {})};
    const std::array arguments{indices.front(), one};
    k::Context original;
    CPPL_CHECK(original.define({k::DefId{0}, "one", {}, z, one}).has_value());
    const auto goal = P::equality(z, indices.front(), one);
    const auto proof = k::ProofTerm::reflexivity();
    const auto accepted = k::check(original, goal, proof, {});
    CPPL_CHECK(accepted.has_value());
    const auto sweep = [&](auto build, std::size_t added) {
        for (std::size_t n = 0; n < 4096; ++n) {
            k::Context trial = original;
            const auto prior = state().live;
            bool success = false;
            try {
                const Inject inject(n);
                success = build(trial);
            } catch (const std::bad_alloc&) {
                CPPL_CHECK(state().live == prior);
                CPPL_CHECK(trial.definition_count() == 1);
                CPPL_CHECK(accepted->matches_context(trial));
                CPPL_CHECK(k::check(trial, goal, proof, {}).has_value());
                continue;
            }
            CPPL_CHECK(success);
            CPPL_CHECK(n > 0);
            CPPL_CHECK(trial.definition_count() == 1 + added);
            CPPL_CHECK(accepted->matches_context(trial) == (added == 0));
            return;
        }
        CPPL_CHECK(false);
    };
    sweep([&](k::Context& c) { return k::define_recursive(c, k::DefId{1}, recurrence, 6).has_value(); }, 8);
    sweep([&](k::Context& c) { return k::apply_family(c, {}, parameters, predicate, indices).has_value(); }, 0);
    sweep([&](k::Context& c) { return k::expand_membership(c, {}, parameters, predicate, arguments).has_value(); }, 0);
}
