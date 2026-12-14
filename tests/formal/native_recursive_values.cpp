// Exercise actual recursive payload copies and all native variant tags.
// This is a regression of the representation contracts, not a C++ proof.
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/substitution.hpp"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace k = cppl::kernel;
namespace {
using Addresses = std::set<const void*>;
template <class> inline constexpr bool unknown = false;
template <class> inline constexpr bool is_box = false;
template <class T> inline constexpr bool is_box<k::Box<T>> = true;
template <class> inline constexpr bool is_vector = false;
template <class T> inline constexpr bool is_vector<std::vector<T>> = true;

template <class T> void walk(const T& x, Addresses& a) {
    if constexpr (is_box<T>) {
        assert(x.operator->() != nullptr);
        assert(a.insert(x.operator->()).second);
        walk(*x, a);
    } else if constexpr (is_vector<T>) {
        if (!x.empty())
            assert(a.insert(x.data()).second);
        for (const auto& y : x)
            walk(y, a);
    } else if constexpr (requires { x.node; }) {
        assert(!x.node.valueless_by_exception());
        std::visit([&](const auto& y) { walk(y, a); }, x.node);
    } else if constexpr (std::is_same_v<T, k::ValueType>) {
        walk(x.projections, a);
    } else if constexpr (std::is_same_v<T, k::IndexedType>) {
        walk(x.element, a);
    } else if constexpr (std::is_same_v<T, k::Call> || std::is_same_v<T, k::Prim>) {
        walk(x.arguments, a);
    } else if constexpr (std::is_same_v<T, k::Projection> || std::is_same_v<T, k::Element>) {
        walk(x.domain, a);
        walk(x.arguments, a);
    } else if constexpr (std::is_same_v<T, k::FloatPrim>) {
        walk(x.type, a);
        walk(x.arguments, a);
    } else if constexpr (std::is_same_v<T, k::Eq>) {
        walk(x.type, a);
        walk(x.lhs, a);
        walk(x.rhs, a);
    } else if constexpr (std::is_same_v<T, k::Forall> || std::is_same_v<T, k::Exists> ||
                         std::is_same_v<T, k::ForallIntroduction>) {
        walk(x.binder, a);
        walk(x.body, a);
    } else if constexpr (std::is_same_v<T, k::Implies>) {
        walk(x.premise, a);
        walk(x.conclusion, a);
    } else if constexpr (std::is_same_v<T, k::And> || std::is_same_v<T, k::Or> ||
                         std::is_same_v<T, k::ConjunctionIntroduction>) {
        walk(x.left, a);
        walk(x.right, a);
    } else if constexpr (std::is_same_v<T, k::ForallElimination>) {
        walk(x.quantified, a);
        walk(x.evidence, a);
        walk(x.argument, a);
    } else if constexpr (std::is_same_v<T, k::ImplicationIntroduction>) {
        walk(x.premise, a);
        walk(x.body, a);
    } else if constexpr (std::is_same_v<T, k::ImplicationElimination>) {
        walk(x.implication, a);
        walk(x.evidence, a);
        walk(x.premise, a);
    } else if constexpr (std::is_same_v<T, k::EqualityElimination>) {
        walk(x.type, a);
        walk(x.lhs, a);
        walk(x.rhs, a);
        walk(x.motive, a);
        walk(x.equality, a);
        walk(x.evidence, a);
    } else if constexpr (std::is_same_v<T, k::ConditionalElimination>) {
        walk(x.type, a);
        walk(x.condition, a);
        walk(x.when_true, a);
        walk(x.when_false, a);
        walk(x.motive, a);
        walk(x.true_case, a);
        walk(x.false_case, a);
    } else if constexpr (std::is_same_v<T, k::ArithmeticFact>) {
        walk(x.proposition, a);
        walk(x.evidence, a);
    } else if constexpr (std::is_same_v<T, k::LinearArithmetic>) {
        walk(x.facts, a);
        walk(x.certificate, a);
    } else if constexpr (std::is_same_v<T, k::FarkasSum>) {
        walk(x.multipliers, a);
    } else if constexpr (std::is_same_v<T, k::IntegerSplit>) {
        walk(x.terms, a);
        walk(x.at_most_zero, a);
        walk(x.at_least_one, a);
    } else if constexpr (std::is_same_v<T, k::DisjunctionCases>) {
        walk(x.first, a);
        walk(x.second, a);
    } else if constexpr (std::is_same_v<T, k::ConjunctionElimination>) {
        walk(x.conjunction, a);
        walk(x.evidence, a);
    } else if constexpr (std::is_same_v<T, k::DisjunctionElimination>) {
        walk(x.disjunction, a);
        walk(x.evidence, a);
        walk(x.left_case, a);
        walk(x.right_case, a);
    } else if constexpr (std::is_same_v<T, k::DisjunctionIntroduction> || std::is_same_v<T, k::FalsityElimination>) {
        walk(x.evidence, a);
    } else if constexpr (std::is_same_v<T, k::UnsignedInduction>) {
        walk(x.binder, a);
        walk(x.base, a);
        walk(x.step, a);
    } else if constexpr (std::is_same_v<T, k::ExistentialIntroduction>) {
        walk(x.binder, a);
        walk(x.witness, a);
        walk(x.body, a);
        walk(x.evidence, a);
    } else if constexpr (std::is_same_v<T, k::ExistentialElimination>) {
        walk(x.existential, a);
        walk(x.evidence, a);
        walk(x.consequence, a);
    } else if constexpr (std::is_same_v<T, k::FloatFact> || std::is_same_v<T, k::IntFact>) {
        walk(x.types, a);
    } else if constexpr (std::is_same_v<T, k::IntType> || std::is_same_v<T, k::FloatType> ||
                         std::is_same_v<T, k::Var> || std::is_same_v<T, k::Literal> ||
                         std::is_same_v<T, k::FloatLiteral> || std::is_same_v<T, k::Falsity> ||
                         std::is_same_v<T, k::Reflexivity> || std::is_same_v<T, k::Hypothesis> ||
                         std::is_same_v<T, std::pair<std::uint32_t, k::Wide>> ||
                         std::is_same_v<T, std::pair<std::uint32_t, std::int64_t>>) {
        // These alternatives have no owning recursive fields.
    } else {
        static_assert(unknown<T>, "unmodeled recursive field");
    }
}

template <class T> void assert_copy(const T& original) {
    T copy{original};
    assert(copy == original);
    Addresses old, fresh;
    walk(original, old);
    walk(copy, fresh);
    assert(old.size() == fresh.size());
    for (const auto* p : old)
        assert(!fresh.contains(p));
    T assigned{original};
    assigned = copy;
    assert(assigned == original);
    Addresses assigned_cells;
    walk(assigned, assigned_cells);
    assert(old.size() == assigned_cells.size());
    for (const auto* p : old)
        assert(!assigned_cells.contains(p));
    for (const auto* p : fresh)
        assert(!assigned_cells.contains(p));
    T moved{std::move(copy)};
    assert(moved == original);
    Addresses moved_cells;
    walk(moved, moved_cells);
    assert(moved_cells == fresh);
}
template <class T> std::size_t test_variants(const std::vector<T>& values) {
    assert(values.size() == std::variant_size_v<decltype(T::node)>);
    for (std::size_t i = 0; i < values.size(); ++i) {
        assert(values[i].node.index() == i);
        assert_copy(values[i]);
    }
    return values.size();
}

void derived_premises() {
    const k::IntType u8{8, k::Signedness::Unsigned};
    const k::Type T{u8};
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto y = k::Term::variable(k::VarIndex{1});
    const auto zero = k::Term::literal(u8, 0);
    const auto one = k::Term::literal(u8, 1);
    const auto body = k::Proposition::equality(T, x, y);
    assert(k::induction_base(u8, body) == k::Proposition::equality(T, zero, x));
    const auto next = k::Term::primitive(k::PrimOp::AddWrap, u8, {x, one});
    const auto less = k::Term::primitive(k::PrimOp::Less, u8, {x, k::Term::literal(u8, 255)});
    const auto range = k::Proposition::equality(k::Type{k::kBoolean}, less, k::Term::literal(k::kBoolean, 1));
    const auto expected = k::Proposition::for_all(
        T, k::Proposition::implication(range, k::Proposition::implication(body, k::Proposition::equality(T, next, y))));
    assert(k::induction_step(u8, body) == expected);
    const auto goal = k::Proposition::equality(T, x, x);
    const auto existential = k::Proposition::exists(T, body);
    const auto& E = std::get<k::Exists>(existential.node);
    assert(k::existential_premise(E, goal) ==
           k::Proposition::for_all(T, k::Proposition::implication(body, k::Proposition::equality(T, y, y))));
    const auto max = k::Term::variable(k::VarIndex{std::numeric_limits<std::uint32_t>::max()});
    const auto bad = k::Proposition::equality(T, max, max);
    try {
        (void)k::induction_step(u8, bad);
        assert(false);
    } catch (const k::SubstitutionOverflow&) {
    }
    try {
        (void)k::existential_premise(E, bad);
        assert(false);
    } catch (const k::SubstitutionOverflow&) {
    }
}
} // namespace
int main() {
    const k::IntType I{8, k::Signedness::Unsigned};
    const k::Type T{I};
    const auto v = k::Type::value("recursive", {T, k::Type::value("nested", {T})});
    const auto index = k::Type::indexed(v, 4);
    const auto fl = k::Type::floating(k::FloatFormat::Binary64);
    std::size_t count = test_variants<k::Type>({T, v, index, fl});
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto literal = k::Term::literal(I, 1);
    const auto call = k::Term::call(k::DefId{0}, {x, literal});
    const auto prim = k::Term::primitive(k::PrimOp::AddWrap, I, {call, literal});
    const auto project = k::Term::project(v, 0, call);
    const auto element = k::Term::element(index, call, literal);
    const auto bits = k::Term::float_literal(k::FloatFormat::Binary64, 0);
    const auto fp = k::Term::float_primitive(k::FloatOp::FAdd, fl, {bits, bits});
    count += test_variants<k::Term>({x, literal, call, prim, project, element, bits, fp});
    const auto P = k::Proposition::equality(T, prim, project);
    const auto Q = k::Proposition::for_all(index, P);
    const auto imp = k::Proposition::implication(Q, P);
    const auto conj = k::Proposition::conjunction(Q, imp);
    const auto disj = k::Proposition::disjunction(conj, P);
    const auto falsity = k::Proposition::falsity();
    const auto ex = k::Proposition::exists(v, disj);
    count += test_variants<k::Proposition>({P, Q, imp, conj, disj, falsity, ex});
    using C = k::ArithmeticCertificate;
    using CBox = k::Box<C>;
    const C sum{k::FarkasSum{{{0, 1}, {1, 2}}}};
    const C split{k::IntegerSplit{{{0, 1}}, 0, CBox{sum}, CBox{sum}}};
    const C cases{k::DisjunctionCases{0, CBox{split}, CBox{sum}}};
    count += test_variants<C>({sum, split, cases});
    using E = k::ProofTerm;
    const auto refl = E::reflexivity();
    const auto hyp = E::hypothesis(k::HypothesisIndex{0});
    const auto all = E::forall_introduction(index, hyp);
    const auto lin = E::linear_arithmetic({k::ArithmeticFact{P, k::Box<E>{all}}}, cases);
    count += test_variants<E>(
        {refl, all, E::forall_elimination(Q, all, element), hyp, E::implication_introduction(P, all),
         E::implication_elimination(imp, all, lin), E::equality_elimination(T, prim, project, P, all, lin),
         E::conditional_elimination(T, x, prim, literal, P, all, lin), lin, E::conjunction_introduction(all, lin),
         E::conjunction_elimination(conj, lin, false), E::disjunction_introduction(lin, true),
         E::disjunction_elimination(disj, all, lin, hyp), E::falsity_elimination(lin),
         E::unsigned_induction(T, all, lin), E::existential_introduction(v, call, P, lin),
         E::existential_elimination(ex, all, lin), E::float_fact(0, {fl, index}), E::int_fact(0, {T})});
    assert(count == 41);
    derived_premises();
    std::cout << "41 native variant layouts; copy/assignment/move and derived-premise regressions passed\n";
}
