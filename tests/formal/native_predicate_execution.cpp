// Exercise the real proposition.cpp::predicate loop and tail. The expected
// results are direct propositions, not obtained from a second checker.
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <cassert>
#include <cstddef>
#include <utility>
#include <vector>
namespace k = cppl::kernel;
int main() {
    const k::IntType integer{8, k::Signedness::Signed};
    const auto lhs = k::Term::literal(integer, 11);
    const auto rhs = k::Term::literal(integer, 22);
    const auto eq = k::Term::primitive(k::PrimOp::Equal, integer, {lhs, rhs});
    const auto ne = k::Term::primitive(k::PrimOp::NotEqual, integer, {lhs, rhs});
    const auto yes = k::Proposition::equality(k::Type{integer}, lhs, rhs);
    const auto no = k::Proposition::equality(k::Type{k::kBoolean}, eq, k::Term::literal(k::kBoolean, 0));
    auto e = eq;
    auto n = ne;
    for (std::size_t depth = 0; depth <= 128; ++depth) {
        const bool even = depth % 2 == 0;
        assert(k::predicate(e, true) == (even ? yes : no));
        assert(k::predicate(e, false) == (even ? no : yes));
        assert(k::predicate(n, true) == (even ? no : yes));
        assert(k::predicate(n, false) == (even ? yes : no));
        e = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {std::move(e)});
        n = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {std::move(n)});
    }
    const auto var = k::Term::variable(k::VarIndex{0});
    const auto malformed_not = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {});
    const auto malformed_eq = k::Term::primitive(k::PrimOp::Equal, integer, {lhs});
    for (const auto& t : {var, malformed_not, malformed_eq}) {
        for (const bool p : {false, true})
            assert(k::predicate(t, p) ==
                   k::Proposition::equality(k::Type{k::kBoolean}, t, k::Term::literal(k::kBoolean, p ? 1 : 0)));
    }
}
