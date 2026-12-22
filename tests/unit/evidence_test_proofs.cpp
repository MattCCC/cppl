// SPEC: SCHEMA-070, SCHEMA-071, SCHEMA-072, SCHEMA-073.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
using N = a::SchemaNode;
using P = cppl::kernel::Proposition;
using Claims = std::vector<a::SchemaClaim>;

const N prop{"prop"}, direct{"direct"}, intro{"intro"}, assumption{"assumption"};
const N x{"ref", 0}, y{"ref", 1}, z{"ref", 2};
const N xy{"imp", 0, {x, y}}, yz{"imp", 0, {y, z}}, xz{"imp", 0, {x, z}};
const std::vector<N> propositions{prop, prop, prop};

N law(std::vector<N> context, std::vector<N> given, N goal, N edge) {
    return {"law",
            0,
            {N{"context", 0, std::move(context)}, N{"given", 0, std::move(given)}, std::move(goal), std::move(edge)}};
}

std::expected<a::SchemaClaim, std::string> reduce(const N& statement, const Claims& prefix) {
    return a::reduce_schema(a::encode_schema(statement), prefix);
}

N lemma(const Claims& prefix, std::size_t position) {
    return {"lemma", position, {N{"d" + prefix.at(position).identity}}};
}

N cut(std::vector<N> steps, N last = assumption) {
    N edge{"cut", 0, {std::move(last)}};
    for (auto& step : steps)
        edge.parts.push_back(std::move(step));
    return edge;
}

std::string refusal(const N& statement, const Claims& prefix) {
    const auto claim = reduce(statement, prefix);
    return claim ? std::string("accepted") : claim.error();
}

// Two lemmas of `(x ==> y), (y ==> z) |- x ==> z`, stated after the
// antecedent was introduced.
Claims chain() {
    Claims claims;
    claims.push_back(reduce(law(propositions, {xy, yz, x}, y, direct), claims).value());
    claims.push_back(reduce(law(propositions, {xy, yz, x, y}, z, direct), claims).value());
    return claims;
}
} // namespace

CPPL_TEST(a_written_proof_is_a_cut_over_claims_of_the_sequent_in_force) {
    const auto claims = chain();
    const auto declared = law(propositions, {xy, yz}, xz, cut({intro, lemma(claims, 0), lemma(claims, 1)}));
    const auto claim = reduce(declared, claims);
    CPPL_CHECK(claim.has_value());
    CPPL_CHECK(claim->goal == P::implication(P::falsity(), P::falsity()));
    // The claim that later Laws apply is the declared statement.
    CPPL_CHECK(claim->statement.parts.at(1) == declared.parts.at(1));
    CPPL_CHECK(claim->statement.parts.at(2) == xz);
    CPPL_CHECK(claim->identity != claims[0].identity && claim->identity != claims[1].identity);
    // The steps are part of the identity.
    const auto unwritten = reduce(law(propositions, {xy, yz}, xz, direct), claims);
    CPPL_CHECK(unwritten && unwritten->identity != claim->identity && unwritten->goal != claim->goal);
    // A goal that is a premise needs no step.
    const auto trivial = reduce(law(propositions, {x}, x, assumption), {});
    CPPL_CHECK(trivial && trivial->goal == claim->goal);
}

CPPL_TEST(a_cut_is_refused_unless_every_step_is_checked_and_the_goal_is_reached) {
    const auto claims = chain();
    const auto with = [&](std::vector<N> steps, N goal = xz, std::vector<N> given = {xy, yz}) {
        return refusal(law(propositions, std::move(given), std::move(goal), cut(std::move(steps))), claims);
    };
    CPPL_CHECK_EQ(with({intro, lemma(claims, 0), lemma(claims, 1)}), std::string("accepted"));
    // SCHEMA-073. The last goal must be a premise, not merely follow from one.
    CPPL_CHECK_EQ(with({intro, lemma(claims, 0)}), std::string("goal is not among the premises"));
    CPPL_CHECK_EQ(with({intro}), std::string("goal is not among the premises"));
    CPPL_CHECK_EQ(refusal(law(propositions, {xy, x}, y, assumption), {}),
                  std::string("goal is not among the premises"));
    CPPL_CHECK_EQ(refusal(law(propositions, {xy, yz}, xz, cut({})), claims), std::string("malformed proof steps"));
    // SCHEMA-072. A lemma is a claim over exactly the sequent in force.
    CPPL_CHECK_EQ(with({lemma(claims, 0), lemma(claims, 1)}),
                  std::string("lemma proven under a different context or premises"));
    CPPL_CHECK_EQ(with({intro, lemma(claims, 1)}), std::string("lemma proven under a different context or premises"));
    CPPL_CHECK_EQ(with({intro, lemma(claims, 0), lemma(claims, 0)}),
                  std::string("lemma proven under a different context or premises"));
    Claims wider;
    wider.push_back(reduce(law({prop, prop, prop, prop}, {xy, yz, x}, y, direct), wider).value());
    CPPL_CHECK_EQ(refusal(law(propositions, {xy, yz}, xz, cut({intro, lemma(wider, 0)})), wider),
                  std::string("lemma proven under a different context or premises"));
    Claims reordered;
    reordered.push_back(reduce(law(propositions, {yz, xy, x}, y, direct), reordered).value());
    CPPL_CHECK_EQ(refusal(law(propositions, {xy, yz}, xz, cut({intro, lemma(reordered, 0)})), reordered),
                  std::string("lemma proven under a different context or premises"));
    // The lemma is named by position and by identity, and it is earlier.
    N foreign{"lemma", 0, {N{"d" + claims[1].identity}}};
    CPPL_CHECK_EQ(with({intro, foreign}), std::string("typed Law dependency identity mismatch"));
    CPPL_CHECK_EQ(with({intro, N{"lemma", 2, {N{"d" + claims[0].identity}}}}), std::string("malformed proof step"));
    CPPL_CHECK_EQ(with({intro, N{"lemma", 0}}), std::string("malformed proof step"));
    CPPL_CHECK_EQ(with({intro, N{"lemma", 0, {N{"d" + claims[0].identity}, N{"named"}}}}),
                  std::string("malformed proof step"));
    CPPL_CHECK_EQ(with({N{"intro", 1}}), std::string("malformed proof step"));
    CPPL_CHECK_EQ(with({N{"admit"}}), std::string("malformed proof step"));
    // SCHEMA-071. Only a leading binder or antecedent is introduced.
    CPPL_CHECK_EQ(with({intro, intro}), std::string("no binder or premise to introduce"));
    const N both{"and", 0, {x, z}};
    CPPL_CHECK_EQ(with({intro, lemma(claims, 0), lemma(claims, 1)}, both),
                  std::string("no binder or premise to introduce"));
    const N either{"or", 0, {x, z}};
    CPPL_CHECK_EQ(with({intro}, either), std::string("no binder or premise to introduce"));
}

CPPL_TEST(an_introduced_binder_takes_the_next_slot_and_moves_the_premises_past_it) {
    const N sort{"sort"}, element{"rigid", 0};
    const N predicate{"fn", 0, {element, prop}};
    const auto holds = [](std::size_t slot) {
        return N{"call", 1, {N{"ref", slot}}};
    };
    const auto every = [&](std::size_t slot) {
        return N{"all", 0, {element, holds(slot)}};
    };
    // Under the opened binder the premise binds slot 3 and the goal reads slot 2.
    Claims claims;
    claims.push_back(reduce(law({sort, predicate, element}, {every(3)}, holds(2), direct), claims).value());
    const auto declared = law({sort, predicate}, {every(2)}, every(2), cut({intro, lemma(claims, 0)}));
    const auto claim = reduce(declared, claims);
    CPPL_CHECK(claim.has_value());
    CPPL_CHECK(claim->statement.parts.at(0).parts.size() == 2);
    CPPL_CHECK(claim->statement.parts.at(2) == every(2));
    // A lemma about another element than the introduced one is refused.
    Claims fixed;
    fixed.push_back(reduce(law({sort, predicate, element}, {every(3)}, holds(2), direct), fixed).value());
    const auto other = law({sort, predicate, element}, {every(3)}, every(3), cut({intro, lemma(fixed, 0)}));
    CPPL_CHECK_EQ(refusal(other, fixed), std::string("lemma proven under a different context or premises"));
    // The context of the lemma must hold the binder that was opened.
    Claims closed;
    closed.push_back(reduce(law({sort, predicate}, {every(2)}, every(2), direct), closed).value());
    CPPL_CHECK_EQ(refusal(law({sort, predicate}, {every(2)}, every(2), cut({intro, lemma(closed, 0)})), closed),
                  std::string("lemma proven under a different context or premises"));
}
