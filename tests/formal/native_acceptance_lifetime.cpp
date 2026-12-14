// Exercise actual check() capabilities, including every allocation failure
// prefix of their assignment. A partially assigned disjunction can be false
// even when both source and destination were accepted before assignment.
#include "cppl/kernel/check.hpp"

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

namespace {
void require_empty(const k::Acceptance& a) {
    assert(!a.has_proposition());
    bool refused = false;
    try {
        (void)a.proposition();
    } catch (const k::InvalidAcceptanceAccess&) {
        refused = true;
    }
    assert(refused);
}

// Exercise direct assignment and the enclosing expected's assignment. The
// successful copy can have a different allocation count; only a failed copy
// must preserve the allocation count and the original capability exactly.
template <class T, class Get> std::size_t assignment_prefixes(const T& source, const T& original, Get get) {
    const auto initial = live;
    std::size_t failures = 0;
    bool finished = false;
    for (std::size_t budget = 0; budget < 4096; ++budget) {
        bool succeeded = false;
        {
            T target = original;
            const auto baseline = live;
            try {
                FailureScope scope(budget);
                target = source;
                succeeded = true;
            } catch (const std::bad_alloc&) {
                assert(!fault);
                assert(get(target).proposition() == get(original).proposition());
                assert(live == baseline);
            }
            if (succeeded)
                assert(get(target).proposition() == get(source).proposition());
        }
        assert(live == initial);
        if (succeeded) {
            finished = true;
            break;
        }
        ++failures;
    }
    assert(finished && failures > 0);
    return failures;
}

void exercise(const k::CheckResult& left, const k::CheckResult& right) {
    const auto& a = left->proposition();
    const auto& b = right->proposition();
    assert(a != b);
    const auto failures =
        assignment_prefixes(*right, *left, [](const k::Acceptance& value) -> const k::Acceptance& { return value; });
    const auto wrapped = assignment_prefixes(right, left, [](const k::CheckResult& value) -> const k::Acceptance& {
        assert(value);
        return *value;
    });
    auto source = *left;
    auto destination = *right;
    const auto initial = live;
    {
        FailureScope scope(0);
        // Both copy and move self-assignment leave the proposition unchanged.
        auto& self = source;
        source = self;
        source = std::move(self);
        assert(source.proposition() == a);
        k::Acceptance moved(std::move(source));
        assert(moved.proposition() == a);
        require_empty(source);
        destination = std::move(moved);
        assert(destination.proposition() == a);
        require_empty(moved);
        // Empty capabilities cannot create a proposition through any special
        // member; copying one also must not allocate.
        k::Acceptance empty_copy(moved);
        require_empty(empty_copy);
        destination = empty_copy;
        require_empty(destination);
        source = std::move(empty_copy);
        require_empty(source);
        require_empty(empty_copy);
    }
    assert(live <= initial);
    // Recovery needs a new genuine capability, not a way to set its payload.
    source = *right;
    assert(source.proposition() == b);
    auto moved_result = left;
    auto target_result = right;
    {
        FailureScope scope(0);
        target_result = std::move(moved_result);
        assert(target_result->proposition() == a);
        // expected still contains an object, but that object is no proof.
        assert(moved_result.has_value());
        require_empty(*moved_result);
    }
    std::cout << "acceptance copy failure prefixes: " << failures << " direct, " << wrapped
              << " expected; moved-from and self-assignment checks passed\n";
}
} // namespace

int main() {
    static_assert(std::is_nothrow_move_constructible_v<k::Acceptance>);
    static_assert(std::is_nothrow_move_assignable_v<k::Acceptance>);
    static_assert(!std::is_constructible_v<k::Acceptance, k::Proposition>);
    static_assert(alignof(k::Proposition) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    const auto initial = live;
    {
        const k::Context context;
        const k::IntType i8{8, k::Signedness::Signed};
        const auto truth = k::Proposition::equality(k::Type{i8}, k::Term::literal(i8, 0), k::Term::literal(i8, 0));
        const auto falsity = k::Proposition::falsity();
        const auto a = k::Proposition::disjunction(truth, falsity);
        const auto b = k::Proposition::disjunction(falsity, truth);
        const auto impossible = k::Proposition::disjunction(falsity, falsity);
        const auto left = k::ProofTerm::disjunction_introduction(k::ProofTerm::reflexivity(), false);
        const auto right = k::ProofTerm::disjunction_introduction(k::ProofTerm::reflexivity(), true);
        const auto checked_a = k::check(context, a, left, {});
        const auto checked_b = k::check(context, b, right, {});
        assert(checked_a && checked_b);
        assert(!k::check(context, impossible, left, {}));
        assert(!k::check(context, impossible, right, {}));
        exercise(checked_a, checked_b);
        // Also exercise a deep recursive payload, not just two small boxes.
        const auto large = k::Proposition::conjunction(a, b);
        const auto other = k::Proposition::conjunction(b, a);
        const auto large_proof = k::ProofTerm::conjunction_introduction(left, right);
        const auto other_proof = k::ProofTerm::conjunction_introduction(right, left);
        const auto checked_large = k::check(context, large, large_proof, {});
        const auto checked_other = k::check(context, other, other_proof, {});
        assert(checked_large && checked_other);
        exercise(checked_large, checked_other);
        // Different variant alternatives exercise the commit path too.
        const auto checked_truth = k::check(context, truth, k::ProofTerm::reflexivity(), {});
        assert(checked_truth);
        exercise(checked_truth, checked_large);
    }
    assert(live == initial);
}
