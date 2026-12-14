// Real Box, variant and vector copy construction under deterministic allocation
// failure. This test is intentionally a separate executable: replacing global
// new must not alter the allocator of the kernel or of other regression tests.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cassert>
#include <cstddef>
#include <cstdlib>
#include <iostream>
#include <new>
#include <string>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace {
// Single-threaded test only. Track every successful ordinary allocation,
// including those in library containers, without allocating bookkeeping data.
std::size_t live_blocks = 0;
std::size_t remaining = 0;
bool fault_enabled = false;

void* allocate(std::size_t n) {
    if (fault_enabled) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++live_blocks;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(live_blocks != 0);
        --live_blocks;
        std::free(p);
    }
}
struct FaultScope {
    explicit FaultScope(std::size_t budget) {
        assert(!fault_enabled);
        remaining = budget;
        fault_enabled = true;
    }
    ~FaultScope() {
        fault_enabled = false;
    }
    FaultScope(const FaultScope&) = delete;
    FaultScope& operator=(const FaultScope&) = delete;
};
} // namespace

// No aligned allocation is exercised by these payload types (all fields have
// ordinary fundamental alignment). Matching sized/array deletes are supplied.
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

namespace {
static_assert(alignof(k::Term) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
static_assert(alignof(k::Type) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
static_assert(alignof(k::Box<k::Term>) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);

template <class T> std::size_t copy_failure_prefixes(const T& original) {
    const T expected{original};
    const auto baseline = live_blocks;
    // Every prefix before the first successful construction must unwind all
    // partially constructed fields. Test each allocation boundary, not just
    // an exception at the first new. A changed implementation can change the
    // number of allocations; the loop discovers that number.
    for (std::size_t budget = 0; budget < 4096; ++budget) {
        bool succeeded = false;
        try {
            FaultScope faults(budget);
            T copy{original};
            assert(copy == expected);
            succeeded = true;
        } catch (const std::bad_alloc&) {
            assert(!fault_enabled);
        }
        assert(live_blocks == baseline);
        assert(original == expected);
        if (succeeded)
            return budget;
    }
    assert(false && "copy did not succeed within the regression budget");
    return 0;
}

template <class T> std::size_t box_assignment_failure_prefixes(const T& source, const T& old) {
    const k::Box<T> src{source};
    for (std::size_t budget = 0; budget < 4096; ++budget) {
        k::Box<T> dst{old};
        const auto* old_address = dst.operator->();
        const auto baseline = live_blocks;
        bool succeeded = false;
        try {
            FaultScope faults(budget);
            auto& assigned = (dst = src);
            assert(&assigned == &dst);
            succeeded = true;
        } catch (const std::bad_alloc&) {
            assert(!fault_enabled);
        }
        assert(*src == source);
        if (succeeded) {
            assert(*dst == source);
            assert(dst.operator->() != src.operator->());
            // Old destination was live while the replacement was allocated.
            assert(dst.operator->() != old_address);
            return budget;
        }
        // Box copy assignment allocates/copies first; it must retain the old
        // destination even if a nested field of the replacement throws.
        assert(dst.operator->() == old_address);
        assert(*dst == old);
        assert(live_blocks == baseline);
    }
    assert(false && "assignment did not succeed within the regression budget");
    return 0;
}

template <class T> std::size_t variant_failure_prefixes(const std::vector<T>& values) {
    assert(values.size() == std::variant_size_v<decltype(T::node)>);
    std::size_t result = 0;
    for (std::size_t i = 0; i < values.size(); ++i) {
        assert(values[i].node.index() == i);
        for (std::size_t j = 0; j < values.size(); ++j)
            assert((values[i] == values[j]) == (i == j));
        T clone{values[i]};
        const auto before_move = live_blocks;
        {
            FaultScope faults(0);
            T moved{std::move(clone)};
            assert(moved == values[i]);
            clone = std::move(moved);
            assert(clone == values[i]);
            assert(live_blocks == before_move);
        }
        result += copy_failure_prefixes(values[i]);
    }
    return result;
}

// Exercise all variant alternatives with recursive payloads, including all
// proof rules and certificate alternatives. These values test object lifetime,
// not whether the logical propositions/evidence happen to be well-typed.
void all_variants() {
    const auto initial = live_blocks;
    std::size_t types, terms, props, certs, evidence, assignments;
    {
        const k::IntType i8{8, k::Signedness::Signed};
        const k::Type T{i8};
        const auto v = k::Type::value(std::string(80, 'v'), {T});
        const auto index = k::Type::indexed(v, 4);
        const auto fl = k::Type::floating(k::FloatFormat::Binary64);
        types = variant_failure_prefixes<k::Type>({T, v, index, fl});
        const auto x = k::Term::variable(k::VarIndex{0});
        const auto lit = k::Term::literal(i8, 1);
        const auto call = k::Term::call(k::DefId{0}, {x, lit});
        const auto prim = k::Term::primitive(k::PrimOp::AddWrap, i8, {call, lit});
        const auto project = k::Term::project(v, 0, call);
        const auto element = k::Term::element(index, call, lit);
        const auto bits = k::Term::float_literal(k::FloatFormat::Binary64, 0);
        const auto fp = k::Term::float_primitive(k::FloatOp::FAdd, fl, {bits, bits});
        terms = variant_failure_prefixes<k::Term>({x, lit, call, prim, project, element, bits, fp});
        using P = k::Proposition;
        const auto eq = P::equality(T, prim, project);
        const auto all = P::for_all(index, eq);
        const auto imp = P::implication(all, eq);
        const auto conj = P::conjunction(eq, imp);
        const auto disj = P::disjunction(conj, eq);
        const auto falsity = P::falsity();
        const auto ex = P::exists(v, eq);
        props = variant_failure_prefixes<P>({eq, all, imp, conj, disj, falsity, ex});
        using C = k::ArithmeticCertificate;
        using CBox = k::Box<C>;
        const C sum{k::FarkasSum{{{0, 1}, {1, 2}}}};
        const C split{k::IntegerSplit{{{0, 1}}, 0, CBox{sum}, CBox{sum}}};
        const C cases{k::DisjunctionCases{0, CBox{split}, CBox{sum}}};
        certs = variant_failure_prefixes<C>({sum, split, cases});
        using E = k::ProofTerm;
        const auto refl = E::reflexivity();
        const auto hyp = E::hypothesis(k::HypothesisIndex{0});
        const auto intro = E::forall_introduction(index, hyp);
        const auto lin = E::linear_arithmetic({k::ArithmeticFact{eq, k::Box<E>{intro}}}, cases);
        evidence = variant_failure_prefixes<E>(
            {refl, intro, E::forall_elimination(all, intro, element), hyp, E::implication_introduction(eq, hyp),
             E::implication_elimination(imp, intro, refl), E::equality_elimination(T, lit, prim, eq, refl, intro),
             E::conditional_elimination(T, lit, prim, call, eq, refl, intro), lin,
             E::conjunction_introduction(intro, refl), E::conjunction_elimination(conj, intro, false),
             E::disjunction_introduction(intro, true), E::disjunction_elimination(disj, intro, refl, hyp),
             E::falsity_elimination(intro), E::unsigned_induction(T, refl, intro),
             E::existential_introduction(v, call, eq, intro), E::existential_elimination(ex, intro, refl),
             E::float_fact(0, {fl}), E::int_fact(0, {T})});
        assignments = box_assignment_failure_prefixes(ex, eq) + box_assignment_failure_prefixes(cases, sum) +
                      box_assignment_failure_prefixes(lin, refl);
        // Self-copy assignment must not allocate, even for a nested payload.
        k::Box<E> self{lin};
        const auto* original = self.operator->();
        const auto before = live_blocks;
        {
            FaultScope faults(0);
            auto& alias = self;
            assert(&(self = alias) == &self);
            assert(self.operator->() == original && *self == lin);
        }
        assert(live_blocks == before);
    }
    assert(live_blocks == initial);
    std::cout << "all 41 variants: " << types << " Type, " << terms << " Term, " << props << " Proposition, " << certs
              << " certificate, " << evidence << " evidence, " << assignments
              << " extra Box assignment failure prefixes; "
              << "no leaked tracked allocations\n";
}
} // namespace

int main() {
    all_variants();
    std::size_t type_failures = 0, term_failures = 0, box_failures = 0;
    std::size_t forest_failures = 0, assignment_failures = 0;
    const auto initial = live_blocks;
    {
        const k::IntType i8{8, k::Signedness::Signed};
        const k::Type integer{i8};
        // Long identities deliberately exceed typical short-string storage.
        const auto inner = k::Type::value(std::string(80, 'a'), {integer, integer});
        const auto outer = k::Type::value(std::string(96, 'b'), {inner, k::Type::indexed(inner, 8)});
        const auto v = k::Term::variable(k::VarIndex{0});
        const auto lit = k::Term::literal(i8, 7);
        const auto projection = k::Term::project(outer, 0, v);
        const auto element = k::Term::element(k::Type::indexed(outer, 4), v, lit);
        const auto term =
            k::Term::call(k::DefId{5}, {projection, element, k::Term::primitive(k::PrimOp::AddWrap, i8, {lit, lit})});
        const k::Box<k::Term> box{term};
        const std::vector<k::Box<k::Term>> forest{box, box, k::Box<k::Term>{element}};
        type_failures = copy_failure_prefixes(outer);
        term_failures = copy_failure_prefixes(term);
        box_failures = copy_failure_prefixes(box);
        forest_failures = copy_failure_prefixes(forest);
        assignment_failures = box_assignment_failure_prefixes(term, lit);
        assert(type_failures > 0 && term_failures > 0 && box_failures > term_failures);
        assert(forest_failures > box_failures && assignment_failures > 0);
        // Moves transfer the allocation rather than copying the payload. A
        // moved-from Box can be destroyed or assigned; it is not dereferenced.
        k::Box<k::Term> from{term};
        const auto* before = from.operator->();
        const auto before_move = live_blocks;
        {
            FaultScope faults(0);
            k::Box<k::Term> moved{std::move(from)};
            assert(from.get_if() == nullptr);
            assert(moved.operator->() == before);
            assert(live_blocks == before_move);
            from = std::move(moved);
            assert(moved.get_if() == nullptr);
            assert(from.operator->() == before);
        }
        assert(live_blocks == before_move);
    }
    assert(live_blocks == initial);
    std::cout << "recursive unwind: " << type_failures << " Type, " << term_failures << " Term, " << box_failures
              << " Box, " << forest_failures << " vector<Box>, " << assignment_failures
              << " Box assignment failure prefixes; "
              << "no leaked tracked allocations\n";
}
