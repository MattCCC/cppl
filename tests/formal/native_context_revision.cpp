// Context identity is part of a proof capability, not a diagnostic name or
// a hash of the goal. Exercise the real check() and Context::define() paths.
#include "cppl/kernel/check.hpp"

#include <cassert>
#include <cstdlib>
#include <iostream>
#include <new>
#include <utility>

namespace k = cppl::kernel;
namespace {
std::size_t live = 0;
std::size_t budget = 0;
bool fault = false;
void* allocate(std::size_t n) {
    if (fault) {
        if (budget == 0)
            throw std::bad_alloc{};
        --budget;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++live;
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
        budget = n;
        fault = true;
    }
    ~FailureScope() {
        fault = false;
    }
    FailureScope(const FailureScope&) = delete;
    FailureScope& operator=(const FailureScope&) = delete;
};
constexpr k::IntType I{8, k::Signedness::Signed};
k::Definition definition(std::uint32_t id, int value) {
    return {k::DefId{id}, "f", {}, k::Type{I}, k::Term::literal(I, value)};
}
k::Proposition goal() {
    return k::Proposition::equality(k::Type{I}, k::Term::call(k::DefId{7}, {}), k::Term::literal(I, 0));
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
    const auto initial = live;
    std::size_t define_failures = 0, assign_failures = 0;
    {
        k::Context good, bad;
        assert(good.define(definition(7, 0)));
        assert(bad.define(definition(7, 1)));
        const auto P = goal();
        const auto proof = k::ProofTerm::reflexivity();
        auto accepted = k::check(good, P, proof, {});
        assert(accepted && accepted->matches_context(good));
        assert(!k::check(bad, P, proof, {}));
        assert(!accepted->matches_context(bad));
        k::Context separate;
        assert(separate.define(definition(7, 0)));
        assert(!accepted->matches_context(separate));
        k::Context copy = good;
        assert(accepted->matches_context(copy));
        k::Context moved = std::move(copy);
        assert(copy.definition_count() == 0 && !accepted->matches_context(copy));
        assert(accepted->matches_context(moved));
        copy = good;
        assert(accepted->matches_context(copy));
        copy = std::move(moved);
        assert(moved.definition_count() == 0 && !accepted->matches_context(moved));
        assert(accepted->matches_context(copy));
        auto& self = copy;
        copy = self;
        copy = std::move(self);
        assert(accepted->matches_context(copy));
        assert(!copy.define(definition(7, 1)));
        assert(accepted->matches_context(copy));
        // Force both revision-token allocation and vector growth failures.
        bool committed = false;
        for (std::size_t n = 0; n < 4096; ++n) {
            k::Context trial = good;
            const auto prior = trial.definition_count();
            auto candidate = definition(8, 0);
            const auto baseline = live;
            bool success = false;
            try {
                FailureScope scope(n);
                assert(trial.define(std::move(candidate)));
                success = true;
            } catch (const std::bad_alloc&) {
                assert(!fault);
            }
            if (success) {
                assert(trial.definition_count() == prior + 1);
                assert(!accepted->matches_context(trial));
                assert(accepted->matches_context(good));
                auto fresh = k::check(trial, P, proof, {});
                assert(fresh && fresh->matches_context(trial) && !fresh->matches_context(good));
                committed = true;
                break;
            }
            assert(trial.definition_count() == prior && trial.lookup(k::DefId{8}) == nullptr);
            assert(accepted->matches_context(trial));
            assert(live == baseline);
            ++define_failures;
        }
        assert(committed && define_failures >= 2);
        // Context copy assignment is a transaction on rows and revision.
        auto bad_token =
            k::check(bad, k::Proposition::equality(k::Type{I}, k::Term::call(k::DefId{7}, {}), k::Term::literal(I, 1)),
                     proof, {});
        assert(bad_token);
        committed = false;
        for (std::size_t n = 0; n < 4096; ++n) {
            k::Context trial = good;
            const auto baseline = live;
            bool success = false;
            try {
                FailureScope scope(n);
                trial = bad;
                success = true;
            } catch (const std::bad_alloc&) {
                assert(!fault);
            }
            if (success) {
                assert(!accepted->matches_context(trial) && bad_token->matches_context(trial));
                assert(!k::check(trial, P, proof, {}));
                committed = true;
                break;
            }
            assert(accepted->matches_context(trial) && !bad_token->matches_context(trial));
            assert(live == baseline);
            ++assign_failures;
        }
        assert(committed && assign_failures > 0);
        auto copied = *accepted;
        auto transferred = std::move(copied);
        assert(!copied.matches_context(good) && transferred.matches_context(good));
        transferred = *bad_token;
        assert(transferred.matches_context(bad) && !transferred.matches_context(good));
        // A retained capability outlives its original context, without
        // retaining an address at which a new unrelated context could appear.
        k::CheckResult detached = [&] {
            k::Context temporary = good;
            return k::check(temporary, P, proof, {});
        }();
        assert(detached && detached->matches_context(good) && !detached->matches_context(bad));
        k::Context empty1, empty2;
        const auto z = k::Term::literal(I, 0);
        auto empty_token = k::check(empty1, k::Proposition::equality(k::Type{I}, z, z), proof, {});
        assert(empty_token && empty_token->matches_context(empty2));
    }
    assert(live == initial);
    std::cout << "context revision: " << define_failures << " define and " << assign_failures
              << " assignment failure prefixes; foreign and stale contexts refused\n";
}
