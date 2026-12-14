// Real check() with a nonempty arithmetic-facts vector and nested frame payloads. Exercise every
// allocation-failure prefix, including reserve, copy, translation, refutation,
// diagnostics and Acceptance publication. This is a separate host executable.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/linear.hpp"

#include <cassert>
#include <cstdlib>
#include <iostream>
#include <new>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace {
std::size_t live = 0, remaining = 0;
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
using P = k::Proposition;
using E = k::ProofTerm;
using C = k::ArithmeticCertificate;
C leaf(std::uint32_t row) {
    return C{k::FarkasSum{{{row, 1}}}};
}
C constant_refutation(const k::ArithmeticSystem& sys) {
    for (std::size_t i = 0; i < sys.constraints.size(); ++i)
        if (sys.constraints[i].terms.empty() && sys.constraints[i].constant > 0)
            return leaf(static_cast<std::uint32_t>(i));
    for (std::size_t i = 0; i < sys.disjunctions.size(); ++i) {
        const auto& d = sys.disjunctions[i];
        if (d[0].terms.empty() && d[0].constant > 0 && d[1].terms.empty() && d[1].constant > 0) {
            auto child = leaf(static_cast<std::uint32_t>(sys.constraints.size()));
            return C{k::DisjunctionCases{static_cast<std::uint32_t>(i), k::Box{child}, k::Box{child}}};
        }
    }
    assert(false && "expected a direct constant contradiction");
    std::abort();
}
std::size_t prefixes(const k::Context& context, const P& goal, const E& evidence, const k::CoreLimits& limits,
                     bool accept) {
    const auto saved_goal = goal;
    const auto saved_evidence = evidence;
    const auto baseline = live;
    for (std::size_t n = 0; n < 16384; ++n) {
        bool completed = false;
        try {
            FailureScope scope(n);
            auto result = k::check(context, goal, evidence, limits);
            assert(result.has_value() == accept);
            if (result)
                assert(result->proposition() == goal);
            completed = true;
        } catch (const std::bad_alloc&) {
            assert(!fault);
        }
        assert(live == baseline && goal == saved_goal && evidence == saved_evidence);
        if (completed)
            return n;
    }
    assert(false && "check did not complete within allocation regression budget");
    std::abort();
}
// Force several growths of both checker vectors while every live element owns
// recursive nominal-type or proposition storage. The leaf reads a hypothesis
// introduced outside the innermost binder. Use a closed premise so shifting
// through the intervening binders does not change it.
std::pair<P, E> framed_payload_case(bool accepted) {
    const k::IntType i8{8, k::Signedness::Signed};
    const k::Type I{i8};
    const auto inner = k::Type::value(std::string(80, 'n'), {I});
    const auto nominal = k::Type::value(std::string(96, 't'), {inner, k::Type::indexed(inner, 3)});
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto premise = P::for_all(nominal, P::equality(nominal, x, x));
    P goal = premise;
    E proof = E::hypothesis(k::HypothesisIndex{accepted ? 0u : 999u});
    for (unsigned i = 0; i < 4; ++i) {
        goal = P::for_all(nominal, goal);
        proof = E::forall_introduction(nominal, proof);
    }
    for (unsigned i = 0; i < 4; ++i) {
        goal = P::implication(premise, goal);
        proof = E::implication_introduction(premise, proof);
    }
    for (unsigned i = 0; i < 4; ++i) {
        goal = P::for_all(nominal, goal);
        proof = E::forall_introduction(nominal, proof);
    }
    return {std::move(goal), std::move(proof)};
}
} // namespace
int main() {
    static_assert(std::is_nothrow_move_constructible_v<k::Type>);
    static_assert(std::is_nothrow_move_constructible_v<k::Proposition>);
    static_assert(std::is_nothrow_destructible_v<k::Type>);
    static_assert(std::is_nothrow_destructible_v<k::Proposition>);
    static_assert(alignof(k::Type) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    static_assert(alignof(k::Proposition) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    static_assert(alignof(k::ProofTerm) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    const auto initial = live;
    std::size_t accepted = 0, refused_fact = 0, refused_cert = 0, framed_accepted = 0, framed_refused = 0;
    {
        k::Context context;
        k::CoreLimits limits;
        const k::IntType i8{8, k::Signedness::Signed};
        const k::Type T{i8};
        const auto one = k::Term::literal(i8, 1);
        const auto two = k::Term::literal(i8, 2);
        const auto expr = k::Term::primitive(k::PrimOp::AddWrap, i8, {one, one});
        const auto goal = P::equality(T, expr, two);
        const std::vector<P> props{goal, goal, goal};
        const auto system = k::arithmetic_system(context, props, goal, limits);
        assert(system);
        const auto cert = constant_refutation(*system);
        assert(k::refutes(*system, cert, limits));
        std::vector<k::ArithmeticFact> facts;
        for (const auto& p : props)
            facts.push_back({p, k::Box{E::reflexivity()}});
        const auto good = E::linear_arithmetic(facts, cert);
        const auto bad_certificate = E::linear_arithmetic(facts, C{k::FarkasSum{}});
        facts.back().evidence = k::Box{E::hypothesis(k::HypothesisIndex{0})};
        const auto bad_fact = E::linear_arithmetic(facts, cert);
        accepted = prefixes(context, goal, good, limits, true);
        refused_fact = prefixes(context, goal, bad_fact, limits, false);
        refused_cert = prefixes(context, goal, bad_certificate, limits, false);
        assert(accepted > 0 && refused_fact > 0 && refused_cert > 0);
        // A failed previous call cannot poison the next fresh verification.
        assert(k::check(context, goal, good, limits));
        const auto [framed_goal, framed_proof] = framed_payload_case(true);
        const auto [bad_goal, bad_proof] = framed_payload_case(false);
        assert(framed_goal == bad_goal);
        assert(k::check(context, framed_goal, framed_proof, limits));
        assert(!k::check(context, bad_goal, bad_proof, limits));
        framed_accepted = prefixes(context, framed_goal, framed_proof, limits, true);
        framed_refused = prefixes(context, bad_goal, bad_proof, limits, false);
        assert(framed_accepted > 0 && framed_refused > 0);
        assert(k::check(context, framed_goal, framed_proof, limits));
    }
    assert(live == initial);
    std::cout << "arithmetic premise scope: " << accepted << " acceptance, " << refused_fact << " fact refusal, "
              << refused_cert << " certificate refusal allocation prefixes\n";
    std::cout << "nested frame payload scope: " << framed_accepted << " acceptance, " << framed_refused
              << " rejection allocation prefixes\n";
}
