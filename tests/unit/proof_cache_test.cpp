// The proof-search cache: its keys, its entries and what propose does with
// what a cache recalls (TRUST.md 32.4, TCB-CACHE-002 to TCB-CACHE-010).
//
// A key names everything a search's answer depends on and nothing else, so an
// edit to a definition a goal calls, directly or through another, changes it,
// and an edit to any other definition does not. An entry is read only when it
// is exactly what this compiler writes for the goal asked under the
// definitions it has now. And whatever a cache recalls is put to the kernel
// for that goal: a cache can save the search and never the check.

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/artifact/proof_cache.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
namespace automation = cppl::automation;
namespace k = cppl::kernel;

const k::IntType kU32{32, k::Signedness::Unsigned};

k::Type u32() {
    return k::Type{kU32};
}

k::Term number(k::Wide value) {
    return k::Term::literal(kU32, value);
}

k::Term call(std::uint32_t id) {
    return k::Term::call(k::DefId{id}, {});
}

k::Proposition less(const k::Term& a, const k::Term& b) {
    return k::Proposition::equality(k::Type{k::kBoolean}, k::Term::primitive(k::PrimOp::Less, kU32, {a, b}),
                                    k::Term::literal(k::kBoolean, 1));
}

k::Definition constant(std::uint32_t id, std::string name, k::Term body) {
    return k::Definition{k::DefId{id}, std::move(name), {}, u32(), std::move(body)};
}

// base() = 10, bound() = base(), other() = `other`, admitted in that order.
k::Context context(k::Wide base = 10, k::Wide other = 7, std::string bound_name = "bound") {
    k::Context made;
    CPPL_CHECK(made.define(constant(0, "base", number(base))).has_value());
    CPPL_CHECK(made.define(constant(1, std::move(bound_name), call(0))).has_value());
    CPPL_CHECK(made.define(constant(2, "other", number(other))).has_value());
    return made;
}

// forall x. x < bound() -> x < limit: linear arithmetic, never definitional.
k::Proposition goal(k::Wide limit = 11) {
    const k::Term x = k::Term::variable(k::VarIndex{0});
    return k::Proposition::for_all(u32(), k::Proposition::implication(less(x, call(1)), less(x, number(limit))));
}

artifact::SearchIdentity identity() {
    return artifact::SearchIdentity{"1.0.0", "cppl-verification-10", cppl::source::hash_bytes("semantics")};
}

std::string key(const k::Context& made, const k::Proposition& asked = goal(),
                const artifact::SearchIdentity& who = identity()) {
    const std::optional<cppl::source::Digest> digest = artifact::search_key(who, made, asked);
    CPPL_CHECK(digest.has_value());
    return digest.has_value() ? digest->to_hex() : std::string{};
}

bool accepted(const k::Context& made, const k::Proposition& asked, const k::ProofTerm& proof) {
    return k::check(made, asked, proof, k::CoreLimits{}).has_value();
}

// A cache held in memory, keyed and read exactly as the directory is.
class MemoryCache final : public automation::SearchCache {
  public:
    std::map<std::string, std::string> entries;
    std::size_t asked = 0;
    std::size_t reused = 0;
    std::size_t rejected = 0;
    std::size_t remembered = 0;

    std::optional<automation::Evidence> recall(const k::Context& made, const k::Proposition& asked_goal) override {
        ++asked;
        const auto found = entries.find(key(made, asked_goal));
        if (found == entries.end()) {
            return std::nullopt;
        }
        auto answer = artifact::read_search_entry(found->second, identity(), made, asked_goal);
        if (!answer.has_value()) {
            return std::nullopt;
        }
        return automation::Evidence{std::move(answer->proof), std::move(answer->strategy)};
    }

    void recalled(const k::Context& /*made*/, const k::Proposition& /*asked_goal*/, bool holds) override {
        ++(holds ? reused : rejected);
    }

    void remember(const k::Context& made, const k::Proposition& asked_goal,
                  const automation::Evidence& evidence) override {
        ++remembered;
        const auto text = artifact::write_search_entry(identity(), made, asked_goal,
                                                       artifact::SearchAnswer{evidence.proof, evidence.strategy});
        CPPL_CHECK(text.has_value());
        if (text.has_value()) {
            entries[key(made, asked_goal)] = *text;
        }
    }
};

// A cache that recalls the same answer for every goal, whatever it was asked.
class ForgingCache final : public automation::SearchCache {
  public:
    explicit ForgingCache(automation::Evidence forged) : forged_(std::move(forged)) {}
    std::size_t rejected = 0;

    std::optional<automation::Evidence> recall(const k::Context& /*made*/,
                                               const k::Proposition& /*asked_goal*/) override {
        return forged_;
    }
    void recalled(const k::Context& /*made*/, const k::Proposition& /*asked_goal*/, bool holds) override {
        rejected += holds ? 0 : 1;
    }
    void remember(const k::Context& /*made*/, const k::Proposition& /*asked_goal*/,
                  const automation::Evidence& /*evidence*/) override {}

  private:
    automation::Evidence forged_;
};

automation::Evidence searched(const k::Context& made, const k::Proposition& asked = goal()) {
    const std::optional<automation::Evidence> found = automation::propose(made, asked);
    CPPL_CHECK(found.has_value());
    CPPL_CHECK(found.has_value() && accepted(made, asked, found->proof));
    return found.value_or(automation::Evidence{k::ProofTerm::reflexivity(), {}});
}

std::string entry(const k::Context& made, const automation::Evidence& evidence, const k::Proposition& asked = goal()) {
    const auto text = artifact::write_search_entry(identity(), made, asked,
                                                   artifact::SearchAnswer{evidence.proof, evidence.strategy});
    CPPL_CHECK(text.has_value());
    return text.value_or(std::string{});
}

// TCB-CACHE-003, TU-004. Bypass the outer cache key and ask the reader
// directly. Even another provable bound needs its own statement, and the
// spelling of bound() hides a change to the definition it calls.
CPPL_TEST(portable_evidence_binds_the_goal_and_its_transitive_definitions) {
    const auto made = context();
    const auto answer = searched(made);
    const auto text = artifact::write_portable(
        made, goal(), artifact::PortableEvidence{"id", "law", "below", {}, answer.strategy, answer.proof});
    CPPL_CHECK(text.has_value());
    if (!text.has_value()) {
        return;
    }
    const auto unrelated = context(10, 8);
    const auto read = artifact::read_portable(*text, unrelated, goal());
    CPPL_CHECK(read.has_value() && accepted(unrelated, goal(), read->proof));
    CPPL_CHECK(!artifact::read_portable(*text, made, goal(12)).has_value());
    CPPL_CHECK(!artifact::read_portable(*text, context(9), goal()).has_value());
}

// SPEC: TRUSTED-002, TU-004. Identity covers the complete portable proof,
// including a definition reached only by a premise, even across hash chunks.
CPPL_TEST(checked_evidence_identity_matches_the_canonical_portable_document) {
    const auto made = context();
    artifact::EvidenceObligation item;
    item.origin = "law";
    item.subject = std::string(8192, 'x');
    item.goal = goal();
    item.proof = searched(made).proof;
    const auto first = artifact::evidence_identity(made, item);
    CPPL_CHECK(first && first->definitions == std::vector<std::string>({"base", "bound"}));
    item.location = {"other.cpp", 44, 13};
    item.strategy = "different display information";
    const auto same = artifact::evidence_identity(context(10, 8), item);
    CPPL_CHECK(first && same && first->digest == same->digest);
    item.premises.push_back({"trusted", less(call(2), number(9))});
    const auto relative = artifact::evidence_identity(made, item);
    const auto canonical = artifact::write_portable(
        made, item.goal, artifact::PortableEvidence{"", item.origin, item.subject, item.premises, "", *item.proof});
    CPPL_CHECK(relative && canonical && relative->digest == cppl::source::hash_bytes(*canonical));
    CPPL_CHECK(first && relative && first->digest != relative->digest);
    CPPL_CHECK(relative && relative->definitions == std::vector<std::string>({"base", "bound", "other"}));
    const auto changed = artifact::evidence_identity(context(10, 8), item);
    CPPL_CHECK(relative && changed && changed->digest != relative->digest);
    item.proof = k::ProofTerm::reflexivity();
    const auto substituted = artifact::evidence_identity(made, item);
    CPPL_CHECK(relative && substituted && substituted->digest != relative->digest);
    item.premises.front().proposition = less(call(3), number(9));
    CPPL_CHECK(!artifact::evidence_identity(made, item));
    item.proof.reset();
    item.premises.clear();
    CPPL_CHECK(!artifact::evidence_identity(made, item));
}

// ---- keys -----------------------------------------------------------------

CPPL_TEST(a_key_is_the_same_for_the_same_question_asked_twice) {
    CPPL_CHECK_EQ(key(context()), key(context()));
    CPPL_CHECK_EQ(key(context()).size(), std::size_t{64});
}

CPPL_TEST(a_key_changes_with_the_goal) {
    CPPL_CHECK(key(context(), goal(11)) != key(context(), goal(12)));
}

// TCB-CACHE-003: a definition the goal calls, and one that definition calls,
// are part of the question.
CPPL_TEST(a_key_changes_with_a_definition_the_goal_depends_on_directly_or_not) {
    CPPL_CHECK(key(context(10)) != key(context(9)));
    CPPL_CHECK(key(context()) != key(context(10, 7, "renamed")));
}

// An edit to a definition the goal does not depend on leaves its entries
// valid.
CPPL_TEST(a_key_does_not_change_with_a_definition_the_goal_does_not_depend_on) {
    CPPL_CHECK_EQ(key(context(10, 7)), key(context(10, 8)));
    k::Context longer = context();
    CPPL_CHECK(longer.define(constant(3, "later", number(1))).has_value());
    CPPL_CHECK_EQ(key(context()), key(longer));
}

// TCB-CACHE-003, TCB-VERSION-002: another compiler, another declared
// semantics or other semantic sources ask another question.
CPPL_TEST(a_key_changes_with_the_compiler_that_searches) {
    artifact::SearchIdentity other = identity();
    other.compiler = "1.0.1";
    CPPL_CHECK(key(context(), goal(), other) != key(context()));
    other = identity();
    other.semantics = "cppl-verification-11";
    CPPL_CHECK(key(context(), goal(), other) != key(context()));
    other = identity();
    other.verifier = cppl::source::hash_bytes("other semantics");
    CPPL_CHECK(key(context(), goal(), other) != key(context()));
}

// TCB-CACHE-004: a dependency that cannot be named is never assumed.
CPPL_TEST(a_goal_calling_a_definition_the_context_lacks_has_no_key) {
    const k::Term x = k::Term::variable(k::VarIndex{0});
    const k::Proposition dangling =
        k::Proposition::for_all(u32(), k::Proposition::implication(less(x, call(9)), less(x, number(11))));
    CPPL_CHECK(!artifact::search_key(identity(), context(), dangling).has_value());
    CPPL_CHECK(!artifact::search_dependencies(context(), dangling, nullptr).has_value());
}

CPPL_TEST(the_portable_question_matches_the_canonical_dependency_document) {
    const auto made = context();
    artifact::EvidenceDocument expected;
    expected.kernel = k::kKernelVersion;
    expected.core = k::kFormalCoreVersion;
    expected.definitions = {constant(0, "base", number(10)), constant(1, "bound", call(0))};
    expected.obligations.emplace_back().goal = goal();
    const auto question = artifact::search_question(made, goal());
    CPPL_CHECK(question.has_value());
    if (question) {
        CPPL_CHECK(question->text == artifact::write_evidence(expected));
        CPPL_CHECK(question->text == artifact::portable_question(made, goal()));
        CPPL_CHECK(question->definitions == (std::vector<std::uint32_t>{0, 1}));
    }
}

CPPL_TEST(the_dependencies_of_a_goal_are_its_callees_closed_in_admission_order) {
    const auto dependencies = artifact::search_dependencies(context(), goal(), nullptr);
    CPPL_CHECK(dependencies.has_value());
    if (dependencies.has_value()) {
        CPPL_CHECK_EQ(dependencies->size(), std::size_t{2});
        CPPL_CHECK_EQ(dependencies->front().name, std::string("base"));
        CPPL_CHECK_EQ(dependencies->back().name, std::string("bound"));
    }
}

// What else a unit admits, and where, numbers a definition and changes nothing it
// means: another unit asking the same question finds the answer, and its proof
// calls the definitions as that unit numbers them.
k::Context elsewhere(k::Wide base) {
    k::Context made;
    CPPL_CHECK(made.define(constant(0, "first", number(3))).has_value());
    CPPL_CHECK(made.define(constant(4, "base", number(base))).has_value());
    CPPL_CHECK(made.define(constant(5, "second", number(4))).has_value());
    CPPL_CHECK(made.define(constant(9, "bound", call(4))).has_value());
    return made;
}

k::Proposition goal_elsewhere() {
    const k::Term x = k::Term::variable(k::VarIndex{0});
    return k::Proposition::for_all(u32(), k::Proposition::implication(less(x, call(9)), less(x, number(11))));
}

CPPL_TEST(an_entry_answers_the_same_question_of_a_unit_that_numbers_its_definitions_otherwise) {
    const k::Context made = context();
    const k::Context other = elsewhere(10);
    CPPL_CHECK_EQ(key(made), key(other, goal_elsewhere()));
    const auto read = artifact::read_search_entry(entry(made, searched(made)), identity(), other, goal_elsewhere());
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read.has_value() && accepted(other, goal_elsewhere(), read->proof));
    // Written from there, the entry is the same text.
    CPPL_CHECK(read.has_value() && entry(other, automation::Evidence{read->proof, read->strategy}, goal_elsewhere()) ==
                                       entry(made, searched(made)));
}

// The search orders terms by the definitions they call, in the order the unit
// admitted them, so a unit that admits them the other way round is not given the
// answer: what its own search finds may be another proof (TCB-CACHE-009).
CPPL_TEST(an_entry_is_refused_by_a_unit_that_admits_its_definitions_in_another_order) {
    const auto admitting = [](std::uint32_t low, std::uint32_t high) {
        k::Context made;
        for (std::uint32_t id = 0; id < 2; ++id) {
            CPPL_CHECK(made.define(id == low ? constant(low, "low", number(3)) : constant(high, "high", number(4)))
                           .has_value());
        }
        return made;
    };
    // forall x. x < low() -> x < high()
    const auto asking = [](std::uint32_t low, std::uint32_t high) {
        const k::Term x = k::Term::variable(k::VarIndex{0});
        return k::Proposition::for_all(u32(), k::Proposition::implication(less(x, call(low)), less(x, call(high))));
    };
    const k::Context made = admitting(0, 1);
    const k::Context other = admitting(1, 0);
    CPPL_CHECK(key(made, asking(0, 1)) != key(other, asking(1, 0)));
    const std::string text = entry(made, searched(made, asking(0, 1)), asking(0, 1));
    CPPL_CHECK(artifact::read_search_entry(text, identity(), made, asking(0, 1)).has_value());
    CPPL_CHECK(!artifact::read_search_entry(text, identity(), other, asking(1, 0)).has_value());
}

// The same numbers with one definition changed ask another question, and the
// entry of the first is refused for it.
CPPL_TEST(an_entry_is_refused_by_a_unit_whose_definition_of_the_same_name_differs) {
    const k::Context made = context();
    const k::Context other = elsewhere(9);
    CPPL_CHECK(key(made) != key(other, goal_elsewhere()));
    CPPL_CHECK(
        !artifact::read_search_entry(entry(made, searched(made)), identity(), other, goal_elsewhere()).has_value());
}

// ---- entries --------------------------------------------------------------

// TCB-CACHE-004. The argument to forall elimination is used only by the
// proof. Its local number happens to match the portable number, even
// after its definition is removed from the document.
CPPL_TEST(an_unchanged_number_cannot_hide_a_missing_proof_dependency) {
    const auto made = context();
    const auto closed = k::Proposition::equality(u32(), number(1), number(1));
    const auto proof = k::ProofTerm::forall_elimination(
        k::Proposition::for_all(u32(), closed), k::ProofTerm::forall_introduction(u32(), k::ProofTerm::reflexivity()),
        call(0));
    CPPL_CHECK(accepted(made, closed, proof));
    const auto text = entry(made, automation::Evidence{proof, "linear-arithmetic"}, closed);
    CPPL_CHECK(artifact::read_search_entry(text, identity(), made, closed).has_value());
    CPPL_CHECK(!artifact::read_search_entry(text, identity(), context(9), closed).has_value());
    auto missing = *artifact::read_evidence(text);
    CPPL_CHECK_EQ(missing.definitions.size(), std::size_t{1});
    missing.definitions.clear();
    CPPL_CHECK(!artifact::read_search_entry(artifact::write_evidence(missing), identity(), made, closed).has_value());
}

CPPL_TEST(an_entry_reads_back_as_the_answer_written) {
    const k::Context made = context();
    const automation::Evidence evidence = searched(made);
    CPPL_CHECK(automation::recallable(evidence.strategy));
    const std::string text = entry(made, evidence);
    const auto keyed = artifact::make_search_entry(identity(), made, goal(), evidence.proof, evidence.strategy);
    CPPL_CHECK(keyed && keyed->text == text && keyed->key.to_hex() == key(made));
    const auto bounded = [&](std::size_t bytes) {
        return artifact::make_search_entry(identity(), made, goal(), evidence.proof, evidence.strategy, bytes);
    };
    // Include the final newline and test every earlier token boundary.
    for (std::size_t bytes = 0; bytes < text.size(); ++bytes) {
        CPPL_CHECK(!bounded(bytes).has_value());
    }
    const auto exact = bounded(text.size());
    CPPL_CHECK(exact && exact->text == text && exact->key.to_hex() == key(made));
    CPPL_CHECK(
        !artifact::make_search_entry(identity(), made, goal(), evidence.proof, std::string(4096, 'a'), text.size())
             .has_value());
    const auto read = artifact::read_search_entry(text, identity(), made, goal());
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read.has_value() && read->proof == evidence.proof);
    CPPL_CHECK(read.has_value() && read->strategy == evidence.strategy);
    // An entry is proof evidence: it rechecks with the kernel alone.
    const auto document = artifact::read_evidence(text);
    CPPL_CHECK(document.has_value() && artifact::recheck(*document).passed());
}

CPPL_TEST(an_entry_is_refused_for_another_goal_or_changed_definitions) {
    const k::Context made = context();
    const std::string text = entry(made, searched(made));
    CPPL_CHECK(!artifact::read_search_entry(text, identity(), made, goal(12)).has_value());
    CPPL_CHECK(!artifact::read_search_entry(text, identity(), context(9), goal()).has_value());
    CPPL_CHECK(!artifact::read_search_entry(text, identity(), context(10, 7, "renamed"), goal()).has_value());
    artifact::SearchIdentity other = identity();
    other.verifier = cppl::source::hash_bytes("other semantics");
    CPPL_CHECK(!artifact::read_search_entry(text, other, made, goal()).has_value());
    // Still read under an edit to a definition it does not depend on.
    CPPL_CHECK(artifact::read_search_entry(text, identity(), context(10, 8), goal()).has_value());
}

CPPL_TEST(an_entry_that_is_not_exactly_one_is_refused) {
    const k::Context made = context();
    const std::string text = entry(made, searched(made));
    const auto refused = [&](const std::string& tampered) {
        return !artifact::read_search_entry(tampered, identity(), made, goal()).has_value();
    };
    CPPL_CHECK(refused(""));
    CPPL_CHECK(refused("x"));
    CPPL_CHECK(refused(text.substr(0, text.size() / 2)));
    CPPL_CHECK(refused(text.substr(0, text.size() - 1)));
    CPPL_CHECK(refused(text + " "));
    CPPL_CHECK(refused(text + text));
    std::string other_kernel = text;
    other_kernel.replace(other_kernel.find("cppl-kernel-"), 12, "cppl-kerneX-");
    CPPL_CHECK(refused(other_kernel));
    auto other_core = *artifact::read_evidence(text);
    other_core.core = "cppl-core-0.16.0";
    CPPL_CHECK(refused(artifact::write_evidence(other_core)));
    const std::string old_format = "(cppl-evidence 0" + text.substr(text.find('\n'));
    CPPL_CHECK(refused(old_format));
    // The document of a search asked under other definitions.
    CPPL_CHECK(refused(entry(context(9), searched(context(9)))));
    // An explicit assumption is no answer.
    artifact::EvidenceDocument assumed = *artifact::read_evidence(text);
    assumed.obligations.front().proof.reset();
    CPPL_CHECK(refused(artifact::write_evidence(assumed)));
    // Nor is a document of two.
    artifact::EvidenceDocument doubled = *artifact::read_evidence(text);
    doubled.obligations.push_back(doubled.obligations.front());
    CPPL_CHECK(refused(artifact::write_evidence(doubled)));
    // Nor one whose proof rests on a premise.
    artifact::EvidenceDocument premised = *artifact::read_evidence(text);
    premised.obligations.front().premises.push_back(artifact::EvidencePremise{"assumed", goal()});
    CPPL_CHECK(refused(artifact::write_evidence(premised)));
    // A canonical portable proof is reusable here only with the exact
    // cache metadata, even if its proof and goal would still check.
    const auto original = *artifact::read_evidence(text);
    auto altered = original;
    altered.obligations.front().origin = "recorded law";
    CPPL_CHECK(refused(artifact::write_evidence(altered)));
    altered = original;
    altered.obligations.front().subject = "foreign";
    CPPL_CHECK(refused(artifact::write_evidence(altered)));
    altered = original;
    altered.obligations.front().id = "foreign";
    CPPL_CHECK(refused(artifact::write_evidence(altered)));
    // Nor one carrying a definition the goal does not depend on.
    artifact::EvidenceDocument padded = *artifact::read_evidence(text);
    padded.definitions.push_back(constant(2, "other", number(7)));
    CPPL_CHECK(refused(artifact::write_evidence(padded)));
}

// ---- propose with a cache -------------------------------------------------

CPPL_TEST(a_found_answer_is_remembered_and_then_reused_after_the_kernel_accepts_it) {
    const k::Context made = context();
    MemoryCache cache;
    const auto first = automation::propose(made, goal(), &cache);
    CPPL_CHECK_EQ(cache.remembered, std::size_t{1});
    CPPL_CHECK_EQ(cache.reused, std::size_t{0});
    const auto second = automation::propose(made, goal(), &cache);
    CPPL_CHECK(second && second->acceptance && second->acceptance->matches_context(made) &&
               second->acceptance->proposition() == goal());
    CPPL_CHECK_EQ(cache.reused, std::size_t{1});
    CPPL_CHECK_EQ(cache.remembered, std::size_t{1});
    CPPL_CHECK(first.has_value() && second.has_value());
    CPPL_CHECK(first.has_value() && second.has_value() && first->proof == second->proof &&
               first->strategy == second->strategy);
    // The same answer as a search without a cache.
    const automation::Evidence uncached = searched(made);
    CPPL_CHECK(second.has_value() && second->proof == uncached.proof && second->strategy == uncached.strategy);
}

// TCB-CACHE-003, TCB-CACHE-007. Keep the claim and premise name fixed.
// The proposition of the trusted premise is part of the checked question.
CPPL_TEST(a_weaker_trusted_premise_cannot_reuse_the_original_answer) {
    const k::Context made = context();
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto asked = [&](const k::Term& bound) {
        const artifact::EvidenceObligation claim{
            "id", "contract", "claim", {}, {}, less(x, number(11)), {{"limit", less(x, bound)}}, std::nullopt};
        return k::Proposition::for_all(u32(), artifact::checked_proposition(claim));
    };
    const auto before = asked(call(1));
    const auto after = asked(number(12));
    CPPL_CHECK(before == goal());
    CPPL_CHECK(key(made, before) != key(made, after));
    MemoryCache cache;
    const auto original = automation::propose(made, before, &cache);
    CPPL_CHECK(original.has_value());
    if (original) {
        CPPL_CHECK(accepted(made, before, original->proof));
        CPPL_CHECK(!accepted(made, after, original->proof));
    }
    CPPL_CHECK_EQ(cache.remembered, std::size_t{1});
    const auto candidate = automation::propose(made, after, &cache);
    if (candidate) {
        CPPL_CHECK(!candidate->acceptance);
        CPPL_CHECK(!accepted(made, after, candidate->proof));
    }
    CPPL_CHECK_EQ(cache.reused, std::size_t{0});
    CPPL_CHECK_EQ(cache.remembered, std::size_t{1});
    CPPL_CHECK(!cache.entries.contains(key(made, after)));
    CPPL_CHECK(automation::propose(made, before, &cache).has_value());
    CPPL_CHECK_EQ(cache.reused, std::size_t{1});
}

CPPL_TEST(a_goal_the_first_strategy_closes_never_consults_the_cache) {
    const k::Context made = context();
    const k::Proposition definitional = k::Proposition::equality(u32(), call(1), number(10));
    MemoryCache cache;
    const auto found = automation::propose(made, definitional, &cache);
    CPPL_CHECK(found.has_value() && accepted(made, definitional, found->proof));
    CPPL_CHECK_EQ(cache.asked, std::size_t{0});
    CPPL_CHECK_EQ(cache.remembered, std::size_t{0});
}

// TCB-CACHE-002: a recalled proof the kernel refuses costs a search, and the
// search's answer is the one an uncached search gives.
CPPL_TEST(a_recalled_proof_the_kernel_refuses_falls_back_to_the_search) {
    const k::Context made = context();
    ForgingCache cache(automation::Evidence{k::ProofTerm::reflexivity(), "linear-arithmetic"});
    const auto found = automation::propose(made, goal(), &cache);
    CPPL_CHECK_EQ(cache.rejected, std::size_t{1});
    const automation::Evidence uncached = searched(made);
    CPPL_CHECK(found.has_value() && found->proof == uncached.proof && found->strategy == uncached.strategy);
}

// A valid proof of another goal is refused for this one: the kernel is asked
// about the goal asked, never about the goal an entry names.
CPPL_TEST(a_recalled_proof_of_another_goal_is_refused) {
    const k::Context made = context();
    const k::Term x = k::Term::variable(k::VarIndex{0});
    const k::Proposition other =
        k::Proposition::for_all(u32(), k::Proposition::implication(less(x, number(3)), less(x, number(4))));
    ForgingCache cache(searched(made, other));
    const auto found = automation::propose(made, goal(11), &cache);
    CPPL_CHECK_EQ(cache.rejected, std::size_t{1});
    const automation::Evidence uncached = searched(made);
    CPPL_CHECK(found.has_value() && found->proof == uncached.proof);
}

// stale caches cannot preserve invalid proofs (AGENTS.md 38): a goal that is
// false stays unproven whatever the cache recalls.
CPPL_TEST(no_recalled_proof_makes_a_false_goal_proven) {
    const k::Context made = context();
    const k::Proposition false_goal = goal(5);
    for (const automation::Evidence& forged :
         {searched(made, goal(11)), automation::Evidence{k::ProofTerm::reflexivity(), "linear-arithmetic"},
          automation::Evidence{searched(made).proof, "definitional-equality"}}) {
        ForgingCache cache(forged);
        const auto found = automation::propose(made, false_goal, &cache);
        CPPL_CHECK(!(found.has_value() && accepted(made, false_goal, found->proof)));
    }
}

// A cache cannot choose the text shown as how a proof was found: an answer
// naming a strategy the search does not run after the first is refused
// unchecked, even when its proof holds.
CPPL_TEST(a_recalled_answer_naming_another_strategy_is_refused) {
    const k::Context made = context();
    CPPL_CHECK(!automation::recallable("definitional-equality"));
    CPPL_CHECK(!automation::recallable("written proof 'p'"));
    CPPL_CHECK(!automation::recallable(""));
    ForgingCache cache(automation::Evidence{searched(made).proof, "forged\nline"});
    const auto found = automation::propose(made, goal(), &cache);
    CPPL_CHECK_EQ(cache.rejected, std::size_t{1});
    CPPL_CHECK(found.has_value() && found->strategy == searched(made).strategy);
}

} // namespace
