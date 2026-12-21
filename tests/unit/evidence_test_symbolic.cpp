// SPEC: SCHEMA-010, SCHEMA-026, SCHEMA-031, SCHEMA-067.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <utility>

namespace {
namespace a = cppl::artifact;
namespace k = cppl::kernel;
using N = a::SchemaNode;
using E = k::ProofTerm;
using P = k::Proposition;
using T = k::Term;

const N nat{"natural"}, zero{"nat_lit"}, n{"ref", 0}, m{"ref", 1}, index{"ref", 3};
const N domain{"fin", 0, {n}};
const N context{"context", 0, {nat, nat, N{"fn", 0, {domain, N{"prop"}}}}};
const N property{"call", 2, {index}};
const N all{"all", 0, {domain, property}};
const N empty{"eq", 0, {n, zero}};
const N finite{"finite", 0, {N{"direct"}}};

N statement(const N& given, const N& goal, const N& edge = finite) {
    return {"law", 0, {context, N{"given", 0, {given}}, goal, edge}};
}

std::expected<a::SchemaClaim, std::string> reduce(const N& law) {
    return a::reduce_schema(a::encode_schema(law), {});
}
} // namespace

CPPL_TEST(typed_symbolic_finite_replay_preserves_the_original_telescope) {
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto z = P::equality(token, T::variable({1}), T::variable({0}));
    const auto p = P::equality(token, T::variable({2}), T::variable({0}));
    auto goal = P::implication(z, P::disjunction(z, p));
    auto proof = E::implication_introduction(z, E::disjunction_introduction(E::hypothesis({0}), false));
    for (std::size_t i = 0; i < 3; ++i) {
        goal = P::for_all(token, std::move(goal));
        proof = E::forall_introduction(token, std::move(proof));
    }
    const auto replay = [&](const N& law) {
        const auto text = a::encode_schema(law);
        const auto claim = a::reduce_schema(text, {});
        CPPL_CHECK(claim);
        a::EvidenceDocument doc;
        doc.kernel = k::kKernelVersion;
        doc.core = k::kFormalCoreVersion;
        doc.obligations.push_back(
            {a::schema_id(text, claim->identity), "law proposition", "symbolic", {}, {}, goal, {}, proof, text});
        return a::recheck(doc).passed();
    };
    CPPL_CHECK(replay(statement(empty, all)));
    const N unit{"finite_unit", 0, {N{"direct"}}};
    const N below{"lt", 0, {n, N{"nat_lit", 1}}};
    CPPL_CHECK(replay(statement(below, all, unit)));
    CPPL_CHECK(!replay(statement(below, all)));
    CPPL_CHECK(!reduce(statement(N{"lt", 0, {n, N{"nat_lit", 2}}}, all, unit)));
    CPPL_CHECK(!reduce(statement(N{"le", 0, {N{"nat_lit", 2}, n}}, all, unit)));
    CPPL_CHECK(!reduce(statement(empty, all, unit)));
    CPPL_CHECK(!reduce(statement(below, N{"top"}, unit)));
    CPPL_CHECK(!reduce(statement(below, all, N{"finite_unit", 0, {finite}})));
    CPPL_CHECK(!replay(statement(N{"le", 0, {N{"nat_lit", 1}, n}}, all, unit)));
    CPPL_CHECK(!replay(statement(N{"eq", 0, {m, zero}}, all)));
    CPPL_CHECK(!replay(statement(empty, N{"some", 0, {domain, property}})));
    CPPL_CHECK(!replay(statement(empty, all, N{"direct"})));
    auto changed = statement(empty, all);
    changed.parts[0].parts[2].parts[0].parts[0] = m;
    changed.parts[2].parts[0].parts[0] = m;
    CPPL_CHECK(!replay(changed));
}

CPPL_TEST(typed_symbolic_finite_requires_an_exact_scoped_projection) {
    CPPL_CHECK(reduce(statement(empty, all)));
    CPPL_CHECK(!reduce(statement(empty, N{"top"})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite"})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 1, {N{"direct"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {finite}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"cases"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"direct"}, N{"direct"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"forall_elim"}}})));
    auto wrong = statement(empty, all);
    wrong.slot = 1;
    CPPL_CHECK(!reduce(wrong));
    wrong = statement(empty, all);
    wrong.tag = "numeric";
    CPPL_CHECK(!reduce(wrong));
    CPPL_CHECK(!reduce(statement(empty, N{"all", 0, {domain, N{"call", 2, {N{"ref", 4}}}}})));
    CPPL_CHECK(!reduce(statement(empty, N{"all", 0, {N{"fin", 0, {m}}, property}})));
    auto deep = N{"top"};
    for (std::size_t i = 12; i > 0; --i) {
        const N use{"call", 2, {N{"ref", 2 + i}}};
        deep = N{"some", 0, {domain, N{"and", 0, {use, std::move(deep)}}}};
    }
    const auto limited = reduce(statement(empty, deep));
    CPPL_CHECK(!limited);
    CPPL_CHECK(limited.error() == "finite projection limit");
}

CPPL_TEST(typed_symbolic_finite_matches_both_natural_guards_and_keeps_the_property) {
    const N truth{"top"}, bottom{"bottom"};
    const N positive{"imp", 0, {empty, bottom}};
    const auto same = [&](const N& original, const N& projected) {
        const auto initial = reduce(statement(truth, original));
        const auto target = reduce(statement(truth, projected, N{"direct"}));
        CPPL_CHECK(initial && target);
        return initial->goal == target->goal;
    };
    const N q{"eq", 0, {m, zero}};
    const N exists{"some", 0, {domain, q}};
    const N expected{"and", 0, {positive, q}};
    CPPL_CHECK(same(exists, expected));
    CPPL_CHECK(!same(exists, N{"and", 0, {positive, truth}}));
    CPPL_CHECK(same(N{"iff", 0, {exists, N{"lt", 0, {zero, n}}}}, N{"iff", 0, {expected, positive}}));
    CPPL_CHECK(same(N{"iff", 0, {exists, N{"le", 0, {n, zero}}}}, N{"iff", 0, {expected, empty}}));
    CPPL_CHECK(same(N{"some", 0, {N{"fin", 0, {zero}}, q}}, N{"and", 0, {N{"imp", 0, {truth, bottom}}, q}}));
    const N one{"fin", 0, {N{"nat_lit", 1}}};
    CPPL_CHECK(same(N{"some", 0, {one, q}}, N{"and", 0, {N{"imp", 0, {bottom, bottom}}, q}}));
}

CPPL_TEST(typed_symbolic_finite_preserves_the_inner_binder_and_the_index_in_a_later_domain) {
    const N inner{"all", 0, {nat, N{"lt", 0, {N{"ref", 4}, n}}}};
    const N lowered{"all", 0, {nat, N{"lt", 0, {index, n}}}};
    const auto constant = reduce(statement(empty, N{"all", 0, {domain, inner}}));
    const auto expected = reduce(statement(empty, N{"or", 0, {empty, lowered}}, N{"direct"}));
    CPPL_CHECK(constant && expected && constant->goal == expected->goal);
    const N smaller{"fin", 0, {N{"value", 0, {index}}}};
    const N dependent{"all", 0, {domain, N{"some", 0, {smaller, N{"top"}}}}};
    CPPL_CHECK(reduce(statement(empty, dependent)));
}
