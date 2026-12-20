// Proof evidence: its writer, its reader and the recheck (SPEC.md FFI-003;
// TRUST.md "Independent rechecking").
//
// Evidence reaches the rechecker from a file, so the reader treats it as
// hostile: it accepts exactly the canonical text of a document of this format
// version within its bounds, and refuses everything else. What a document
// claims is decided by the kernel alone: a tampered proof, goal or premise list
// is read without complaint and then refused by kernel::check.

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
namespace kernel = cppl::kernel;

using kernel::ProofTerm;
using kernel::Proposition;
using kernel::Term;
using kernel::Type;

const kernel::IntType kU32{32, kernel::Signedness::Unsigned};
const kernel::IntType kS64{64, kernel::Signedness::Signed};

Type u32() {
    return Type::integer(32, kernel::Signedness::Unsigned);
}

Term number(kernel::Wide value) {
    return Term::literal(kU32, value);
}

// add(x, y) = x + y, wrapping, over 32-bit unsigned values.
kernel::Definition add() {
    return kernel::Definition{
        kernel::DefId{0},
        "add",
        {u32(), u32()},
        u32(),
        Term::primitive(kernel::PrimOp::AddWrap, kU32,
                        {Term::variable(kernel::VarIndex{1}), Term::variable(kernel::VarIndex{0})})};
}

Proposition sum_is(kernel::Wide lhs, kernel::Wide rhs, kernel::Wide total) {
    return Proposition::equality(u32(), Term::call(kernel::DefId{0}, {number(lhs), number(rhs)}), number(total));
}

artifact::EvidenceObligation obligation(std::string id, Proposition goal, ProofTerm proof) {
    artifact::EvidenceObligation recorded;
    recorded.id = std::move(id);
    recorded.origin = "law proposition";
    recorded.subject = "sample";
    recorded.location = {"sample.cpp", 3, 5};
    recorded.strategy = "definitional-equality";
    recorded.goal = std::move(goal);
    recorded.proof = std::move(proof);
    return recorded;
}

// A document the kernel accepts: a closed sum by definitional equality, a goal
// proven relative to two trusted premises by the second of them, and an
// explicit assumption.
artifact::EvidenceDocument accepted() {
    artifact::EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    document.definitions.push_back(add());
    document.obligations.push_back(obligation("0000000000000001", sum_is(2, 3, 5), ProofTerm::reflexivity()));

    // Both premises are false, which is why they are trusted: the kernel
    // checks the goal relative to them and supposes nothing else.
    const Proposition first = sum_is(1, 1, 3);
    const Proposition second = sum_is(7, 7, 8);
    artifact::EvidenceObligation relative = obligation(
        "0000000000000002", second,
        ProofTerm::implication_introduction(
            first, ProofTerm::implication_introduction(second, ProofTerm::hypothesis(kernel::HypothesisIndex{0}))));
    relative.premises = {{"first premise", first}, {"second premise", second}};
    relative.strategy = "written proof 'by_second'";
    document.obligations.push_back(std::move(relative));

    artifact::EvidenceObligation assumed = obligation("0000000000000003", sum_is(1, 1, 3), ProofTerm::reflexivity());
    assumed.proof.reset();
    assumed.strategy = "explicit trusted assumption";
    document.obligations.push_back(std::move(assumed));
    return document;
}

// A document holding every type, term, proposition, proof and certificate
// former, and the extreme value of every numeric field. Nothing in it need be
// accepted by the kernel: it is what the format must carry unchanged.
artifact::EvidenceDocument every_former() {
    const kernel::Wide least = std::numeric_limits<kernel::Wide>::min();
    const kernel::Wide greatest = std::numeric_limits<kernel::Wide>::max();
    const std::uint32_t widest = std::numeric_limits<std::uint32_t>::max();
    const Type pair =
        Type::value("struct pair (with spaces) \n\"quoted\"", {u32(), Type::integer(64, kernel::Signedness::Signed)});
    const Type array = Type::indexed(pair, greatest);
    const Term x = Term::variable(kernel::VarIndex{widest});
    const Term every_term = Term::primitive(
        kernel::PrimOp::Select, kU32,
        {Term::primitive(kernel::PrimOp::Less, kU32, {x, Term::literal(kS64, least)}),
         Term::project(pair, widest, Term::element(array, Term::variable(kernel::VarIndex{0}), number(greatest))),
         Term::call(kernel::DefId{widest}, {})});
    const Proposition equal = Proposition::equality(u32(), every_term, number(0));
    const Proposition every_proposition = Proposition::for_all(
        array, Proposition::implication(Proposition::conjunction(equal, Proposition::falsity()),
                                        Proposition::disjunction(equal, Proposition::exists(array, equal))));

    kernel::ArithmeticCertificate farkas{kernel::FarkasSum{{{0, least}, {widest, greatest}}}};
    kernel::ArithmeticCertificate cases{kernel::DisjunctionCases{widest, kernel::Box(farkas), kernel::Box(farkas)}};
    kernel::ArithmeticCertificate split{kernel::IntegerSplit{
        {{1, std::numeric_limits<std::int64_t>::min()}, {widest, std::numeric_limits<std::int64_t>::max()}},
        std::numeric_limits<std::int64_t>::min(),
        kernel::Box(cases),
        kernel::Box(farkas)}};

    const ProofTerm hypothesis = ProofTerm::hypothesis(kernel::HypothesisIndex{widest});
    std::vector<kernel::ArithmeticFact> facts;
    facts.push_back(kernel::ArithmeticFact{equal, kernel::Box(hypothesis)});
    facts.push_back(kernel::ArithmeticFact{every_proposition, kernel::Box(ProofTerm::reflexivity())});
    const ProofTerm arithmetic = ProofTerm::linear_arithmetic(std::move(facts), split);
    const ProofTerm every_proof = ProofTerm::forall_introduction(
        array,
        ProofTerm::conjunction_introduction(
            ProofTerm::implication_introduction(
                equal, ProofTerm::implication_elimination(
                           every_proposition, ProofTerm::forall_elimination(every_proposition, hypothesis, x),
                           ProofTerm::equality_elimination(u32(), x, every_term, equal, arithmetic, hypothesis))),
            ProofTerm::disjunction_elimination(
                Proposition::disjunction(equal, equal),
                ProofTerm::conjunction_elimination(Proposition::conjunction(equal, equal), hypothesis, true),
                ProofTerm::existential_elimination(Proposition::exists(array, equal),
                                                   ProofTerm::existential_introduction(array, x, equal, hypothesis),
                                                   ProofTerm::disjunction_introduction(hypothesis, false)),
                ProofTerm::falsity_elimination(ProofTerm::conditional_elimination(
                    u32(), x, every_term, number(1), equal,
                    ProofTerm::unsigned_induction(u32(), ProofTerm::reflexivity(), hypothesis), hypothesis)))));

    artifact::EvidenceDocument document;
    document.kernel = "a kernel (of no release)";
    document.core = "";
    document.definitions.push_back(kernel::Definition{kernel::DefId{widest}, "", {}, array, every_term});
    document.definitions.push_back(add());
    artifact::EvidenceObligation recorded = obligation(std::string("\0(\n) 12:", 8), every_proposition, every_proof);
    recorded.location = {"", widest, 0};
    recorded.premises = {{std::string("\0", 1), equal}, {"(premise)", every_proposition}};
    document.obligations.push_back(std::move(recorded));
    artifact::EvidenceObligation assumed = obligation("", Proposition::falsity(), ProofTerm::reflexivity());
    assumed.proof.reset();
    document.obligations.push_back(std::move(assumed));
    return document;
}

std::string replaced(std::string text, std::string_view from, std::string_view to) {
    const std::size_t at = text.find(from);
    CPPL_CHECK(at != std::string::npos);
    CPPL_CHECK(text.find(from, at + 1) == std::string::npos);
    return text.replace(at, from.size(), to);
}

bool refused_saying(std::string_view text, std::string_view reason) {
    const auto read = artifact::read_evidence(text);
    return !read.has_value() && read.error().find(reason) != std::string::npos;
}

artifact::Recheck recheck_text(const std::string& text) {
    const auto read = artifact::read_evidence(text);
    CPPL_CHECK(read.has_value());
    return artifact::recheck(*read);
}

} // namespace

CPPL_TEST(every_former_reads_back_as_written) {
    const artifact::EvidenceDocument document = every_former();
    const std::string text = artifact::write_evidence(document);
    const auto read = artifact::read_evidence(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(artifact::write_evidence(*read), text);
    CPPL_CHECK_EQ(read->kernel, document.kernel);
    CPPL_CHECK_EQ(read->core, document.core);
    CPPL_CHECK_EQ(read->definitions.size(), document.definitions.size());
    for (std::size_t index = 0; index < document.definitions.size(); ++index) {
        CPPL_CHECK(read->definitions[index].id == document.definitions[index].id);
        CPPL_CHECK_EQ(read->definitions[index].name, document.definitions[index].name);
        CPPL_CHECK(read->definitions[index].parameters == document.definitions[index].parameters);
        CPPL_CHECK(read->definitions[index].result == document.definitions[index].result);
        CPPL_CHECK(read->definitions[index].body == document.definitions[index].body);
    }
    CPPL_CHECK_EQ(read->obligations.size(), document.obligations.size());
    for (std::size_t index = 0; index < document.obligations.size(); ++index) {
        const artifact::EvidenceObligation& expected = document.obligations[index];
        const artifact::EvidenceObligation& actual = read->obligations[index];
        CPPL_CHECK_EQ(actual.id, expected.id);
        CPPL_CHECK_EQ(actual.origin, expected.origin);
        CPPL_CHECK_EQ(actual.subject, expected.subject);
        CPPL_CHECK_EQ(actual.location.file, expected.location.file);
        CPPL_CHECK_EQ(actual.location.line, expected.location.line);
        CPPL_CHECK_EQ(actual.location.column, expected.location.column);
        CPPL_CHECK_EQ(actual.strategy, expected.strategy);
        CPPL_CHECK(actual.goal == expected.goal);
        CPPL_CHECK_EQ(actual.premises.size(), expected.premises.size());
        for (std::size_t premise = 0; premise < expected.premises.size(); ++premise) {
            CPPL_CHECK_EQ(actual.premises[premise].name, expected.premises[premise].name);
            CPPL_CHECK(actual.premises[premise].proposition == expected.premises[premise].proposition);
        }
        CPPL_CHECK_EQ(actual.proof.has_value(), expected.proof.has_value());
        if (expected.proof.has_value() && actual.proof.has_value()) {
            CPPL_CHECK(*actual.proof == *expected.proof);
        }
    }
}

CPPL_TEST(writing_is_deterministic_and_one_item_per_line) {
    const std::string text = artifact::write_evidence(accepted());
    CPPL_CHECK_EQ(artifact::write_evidence(accepted()), text);
    CPPL_CHECK(text.starts_with("(cppl-evidence 1\n(kernel "));
    CPPL_CHECK(text.ends_with(")))\n"));
    CPPL_CHECK(text.find("\n(define 0 3:add (params (int 32 u) (int 32 u)) (int 32 u) "
                         "(prim add_wrap 32 u (var 1) (var 0))))\n") != std::string::npos);
}

CPPL_TEST(the_checked_proposition_puts_the_first_premise_outermost) {
    const artifact::EvidenceObligation relative = accepted().obligations[1];
    const Proposition expected = Proposition::implication(
        relative.premises[0].proposition, Proposition::implication(relative.premises[1].proposition, relative.goal));
    CPPL_CHECK(artifact::checked_proposition(relative) == expected);
}

CPPL_TEST(every_truncation_is_refused) {
    const std::string text = artifact::write_evidence(accepted());
    for (std::size_t size = 0; size < text.size(); ++size) {
        CPPL_CHECK(!artifact::read_evidence(std::string_view(text).substr(0, size)).has_value());
    }
}

CPPL_TEST(another_format_version_is_refused) {
    const std::string text = artifact::write_evidence(accepted());
    CPPL_CHECK(refused_saying(replaced(text, "(cppl-evidence 1\n", "(cppl-evidence 2\n"), "format version 2"));
    CPPL_CHECK(refused_saying(replaced(text, "(cppl-evidence 1\n", "(cppl-evidence 0\n"), "format version 0"));
    CPPL_CHECK(refused_saying(replaced(text, "(cppl-evidence 1\n", "(cppl-evidence 99999999999\n"), "range"));
    CPPL_CHECK(refused_saying(replaced(text, "(cppl-evidence 1\n", "(cppl-proofs 1\n"), "not a C++L proof evidence"));
    CPPL_CHECK(refused_saying("", "not a C++L proof evidence"));
}

CPPL_TEST(a_document_past_its_bounds_is_refused_unread) {
    CPPL_CHECK(refused_saying(std::string(artifact::kMaxEvidenceBytes + 1, '('), "larger than"));

    std::string deep = "(cppl-evidence 1\n(kernel 0:)\n(core 0:)\n(definitions\n(define 0 0: (params) (int 32 u) ";
    for (std::size_t level = 0; level <= artifact::kMaxEvidenceDepth; ++level) {
        deep += "(call 0 ";
    }
    CPPL_CHECK(refused_saying(deep, "nest deeper"));

    CPPL_CHECK(refused_saying("(cppl-evidence 1\n(kernel 70000:", "longer than"));
    CPPL_CHECK(refused_saying("(cppl-evidence 1\n(kernel 5:ab)", "longer than"));
}

// The bound is chosen so that what the reader accepts, the writer, the reader
// and the kernel all get through within the stack, in a sanitized build too.
CPPL_TEST(a_document_nested_to_its_bound_is_read_and_checked) {
    // The document, its obligations, the obligation and its proof enclose the
    // proof's forms; the obligation, an equality and its terms enclose the goal's.
    const std::size_t depth = artifact::kMaxEvidenceDepth - 5;
    Proposition goal =
        Proposition::equality(u32(), Term::variable(kernel::VarIndex{0}), Term::variable(kernel::VarIndex{0}));
    ProofTerm proof = ProofTerm::reflexivity();
    for (std::size_t level = 0; level < depth; ++level) {
        goal = Proposition::for_all(u32(), std::move(goal));
        proof = ProofTerm::forall_introduction(u32(), std::move(proof));
    }
    artifact::EvidenceDocument document = accepted();
    document.obligations = {obligation("deep", std::move(goal), std::move(proof))};
    const artifact::Recheck result = recheck_text(artifact::write_evidence(document));
    CPPL_CHECK(result.passed());
    CPPL_CHECK(result.obligations[0].status == artifact::RecheckStatus::Proven);
}

CPPL_TEST(only_the_canonical_spelling_is_read) {
    const std::string text = artifact::write_evidence(accepted());
    CPPL_CHECK(artifact::read_evidence(text).has_value());
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u 05)"), "canonical"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u  5)"), "canonical"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u 5 )"), "canonical"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u -0)"), "canonical"));
    CPPL_CHECK(refused_saying(text.substr(0, text.size() - 1), "canonical"));
    CPPL_CHECK(refused_saying(text + "\n", "canonical"));
    CPPL_CHECK(refused_saying(text + "(", "follow the end"));
}

CPPL_TEST(an_unknown_or_malformed_former_is_refused) {
    const std::string text = artifact::write_evidence(accepted());
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(literal 32 u 5)"), "unknown term former 'literal'"));
    CPPL_CHECK(refused_saying(replaced(text, "add_wrap", "add_wide"), "unknown primitive 'add_wide'"));
    CPPL_CHECK(refused_saying(replaced(text, "(proof (refl))", "(proof (axiom))"), "unknown proof former 'axiom'"));
    CPPL_CHECK(refused_saying(replaced(text, "(trusted)", "(admitted)"), "'proof' or 'trusted'"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 x 5)"), "signedness"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u 5:abcde)"), "string was found"));
    CPPL_CHECK(refused_saying(replaced(text, "(hyp 0)", "(hyp 4294967296)"), "range of its field"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u 170141183460469231731687303715884105728)"),
                              "range of a 128-bit integer"));
    CPPL_CHECK(refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u 99999999999999999999999999999999999999999)"),
                              "range of a 128-bit integer"));
    CPPL_CHECK(
        refused_saying(replaced(text, "(lit 32 u 5)", "(lit 32 u " + std::string(4096, '0') + "5)"), "more digits"));
}

// SPEC: DEP-007 TERMINATION-002 SOUND-001
CPPL_TEST(derived_normalization_and_evidence_have_a_portable_known_answer) {
    kernel::Context context;
    const auto step = Term::primitive(kernel::PrimOp::AddWrap, kU32, {Term::variable(kernel::VarIndex{0}), number(1)});
    const auto specialized =
        kernel::define_recursive(context, kernel::DefId{10}, {{}, u32(), number(4294967295ULL), step}, 1);
    CPPL_CHECK(specialized.has_value());
    const auto call = Term::call(*specialized, {});
    CPPL_CHECK(kernel::normalize(context, call) == number(0));
    artifact::EvidenceDocument document;
    document.kernel = kernel::kKernelVersion;
    document.core = kernel::kFormalCoreVersion;
    document.definitions = context.definitions();
    document.obligations.push_back(
        obligation("0000000000000001", Proposition::equality(u32(), call, number(0)), ProofTerm::reflexivity()));
    const auto counted = [](const std::string& value) {
        return std::to_string(value.size()) + ":" + value;
    };
    const std::string golden =
        "(cppl-evidence 1\n(kernel " + counted(document.kernel) + ")\n(core " + counted(document.core) +
        ")\n"
        "(definitions\n"
        "(define 10 4:step (params (int 0 s) (int 32 u)) (int 32 u) (prim add_wrap 32 u (var 0) (lit 32 u 1)))\n"
        "(define 11 4:zero (params) (int 32 u) (lit 32 u 4294967295))\n"
        "(define 12 9:successor (params) (int 32 u) (call 10 (lit 0 s 0) (call 11))))\n"
        "(obligations\n"
        "(obligation 16:0000000000000001 15:law proposition 6:sample (at 10:sample.cpp 3 5) "
        "21:definitional-equality (eq (int 32 u) (call 12) (lit 32 u 0)) (premises) (proof (refl)))))\n";
    CPPL_CHECK_EQ(artifact::write_evidence(document), golden);
    const auto replay = recheck_text(golden);
    CPPL_CHECK(replay.passed());
    CPPL_CHECK(replay.obligations.at(0).status == artifact::RecheckStatus::Proven);
}

// SPEC: DEP-007 SOUND-001. Every compiler in the CI matrix must emit these
// same bytes for a dependent projection under a pair of enclosing binders.
CPPL_TEST(indexed_family_evidence_has_a_portable_known_answer) {
    const Type key = Type::integer(64, kernel::Signedness::Unsigned);
    const Type cell = Type::value("Cell", {u32(), Type{kS64}});
    const Type cells = Type::indexed(cell, 17);
    const auto var = [](std::uint32_t slot) {
        return Term::variable(kernel::VarIndex{slot});
    };
    const auto read = [&](std::uint32_t slot) {
        return Term::project(cell, 1, Term::element(cells, var(slot + 1), var(slot)));
    };
    const auto member = kernel::expand_membership({}, std::array{cells, key}, std::array{cells, key, Type{kS64}},
                                                  Proposition::equality(Type{kS64}, read(1), var(0)),
                                                  std::array{var(1), var(0), read(0)});
    CPPL_CHECK(member.has_value());
    artifact::EvidenceDocument document;
    document.kernel = kernel::kKernelVersion;
    document.core = kernel::kFormalCoreVersion;
    document.obligations.push_back(obligation(
        "0000000000000001", Proposition::for_all(cells, Proposition::for_all(key, *member)),
        ProofTerm::forall_introduction(cells, ProofTerm::forall_introduction(key, ProofTerm::reflexivity()))));
    const auto counted = [](const std::string& value) {
        return std::to_string(value.size()) + ":" + value;
    };
    const std::string domain = "(indexed 17 (value 4:Cell (int 32 u) (int 64 s)))";
    const std::string field = "(proj (value 4:Cell (int 32 u) (int 64 s)) 1 (elem " + domain + " (var 1) (var 0)))";
    const std::string golden =
        "(cppl-evidence 1\n(kernel " + counted(document.kernel) + ")\n(core " + counted(document.core) +
        ")\n(definitions)\n(obligations\n"
        "(obligation 16:0000000000000001 15:law proposition 6:sample (at 10:sample.cpp 3 5) "
        "21:definitional-equality (forall " +
        domain + " (forall (int 64 u) (eq (int 64 s) " + field + " " + field + "))) (premises) (proof (forall_intro " +
        domain + " (forall_intro (int 64 u) (refl)))))))\n";
    CPPL_CHECK_EQ(artifact::write_evidence(document), golden);
    const auto replay = recheck_text(golden);
    CPPL_CHECK(replay.passed());
    CPPL_CHECK(replay.obligations.at(0).status == artifact::RecheckStatus::Proven);
    const auto altered = recheck_text(replaced(golden, "(forall_intro (int 64 u)", "(forall_intro (int 64 s)"));
    CPPL_CHECK(altered.obligations.at(0).status == artifact::RecheckStatus::Rejected);
}

CPPL_TEST(recursive_family_evidence_rechecks_from_ordinary_definitions) {
    kernel::Context context;
    const auto self = Term::variable(kernel::VarIndex{0});
    const auto index = Term::variable(kernel::VarIndex{1});
    const auto step = Term::primitive(kernel::PrimOp::AddWrap, kU32, {self, number(3)});
    const auto specialized = kernel::define_recursive(context, kernel::DefId{10}, {{}, u32(), number(1), step}, 9);
    CPPL_CHECK(specialized.has_value());
    const auto family =
        kernel::apply_family(context, {}, std::array{u32(), u32()}, Proposition::equality(u32(), self, index),
                             std::array{Term::call(*specialized, {})});
    CPPL_CHECK(family.has_value());
    auto document = accepted();
    document.definitions = context.definitions();
    document.obligations.clear();
    document.obligations.push_back(
        obligation("0000000000000001", kernel::instantiate(family->membership, number(28)), ProofTerm::reflexivity()));
    const auto original = recheck_text(artifact::write_evidence(document));
    CPPL_CHECK(original.passed());
    CPPL_CHECK(original.obligations.at(0).status == artifact::RecheckStatus::Proven);
    document.definitions.at(1).body = number(2);
    const auto changed = recheck_text(artifact::write_evidence(document));
    CPPL_CHECK(changed.obligations.at(0).status == artifact::RecheckStatus::Rejected);
    document.definitions.at(1).body = Term::call(*specialized, {});
    CPPL_CHECK(recheck_text(artifact::write_evidence(document)).refused.has_value());
}

CPPL_TEST(accepted_evidence_rechecks) {
    const artifact::Recheck result = recheck_text(artifact::write_evidence(accepted()));
    CPPL_CHECK(!result.refused.has_value());
    CPPL_CHECK_EQ(result.obligations.size(), std::size_t{3});
    CPPL_CHECK(result.obligations[0].status == artifact::RecheckStatus::Proven);
    CPPL_CHECK(result.obligations[1].status == artifact::RecheckStatus::ProvenRelative);
    CPPL_CHECK(result.obligations[2].status == artifact::RecheckStatus::Trusted);
    CPPL_CHECK(result.passed());
}

// `@Z` needs no former of its own: it is the integer type of width 0, written
// `(int 0 s)`, and its literals are as wide as the core holds (KERNEL.md 3).
CPPL_TEST(evidence_over_the_integers_reads_back_and_rechecks) {
    const kernel::IntType z = kernel::kMathInteger;
    const Type integers{z};
    const kernel::Wide big = kernel::Wide{1} << 100;
    const Term shifted = Term::primitive(
        kernel::PrimOp::SubWrap, z,
        {Term::primitive(kernel::PrimOp::AddWrap, z, {Term::variable(kernel::VarIndex{0}), Term::literal(z, big)}),
         Term::literal(z, big)});
    const Proposition identity =
        Proposition::for_all(integers, Proposition::equality(integers, shifted, Term::variable(kernel::VarIndex{0})));
    const Proposition body =
        Proposition::equality(integers, Term::variable(kernel::VarIndex{0}), Term::literal(z, big));

    artifact::EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    document.obligations.push_back(
        obligation("0000000000000001", identity, ProofTerm::forall_introduction(integers, ProofTerm::reflexivity())));
    document.obligations.push_back(obligation(
        "0000000000000002", Proposition::exists(integers, body),
        ProofTerm::existential_introduction(integers, Term::literal(z, big), body, ProofTerm::reflexivity())));

    const std::string text = artifact::write_evidence(document);
    CPPL_CHECK(text.find("(forall (int 0 s)") != std::string::npos);
    CPPL_CHECK(text.find("(lit 0 s 1267650600228229401496703205376)") != std::string::npos);
    const auto read = artifact::read_evidence(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(artifact::write_evidence(*read), text);
    const artifact::Recheck result = artifact::recheck(*read);
    CPPL_CHECK(result.passed());

    // The same evidence at width 0 unsigned names no type, and a witness one
    // off is not the integer the body states.
    const artifact::Recheck unsigned_width = recheck_text(replaced(text, "(forall (int 0 s)", "(forall (int 0 u)"));
    CPPL_CHECK(unsigned_width.obligations[0].status == artifact::RecheckStatus::Rejected);
    const artifact::Recheck off_by_one =
        recheck_text(replaced(text, "(exists_intro (int 0 s) (lit 0 s 1267650600228229401496703205376)",
                              "(exists_intro (int 0 s) (lit 0 s 1267650600228229401496703205377)"));
    CPPL_CHECK(off_by_one.obligations[1].status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(off_by_one.obligations[0].status == artifact::RecheckStatus::Proven);
}

// The float formers of RFC 0030: `(float F)`, `(flit F BITS)`, `(fprim OP TYPE
// ARGS...)` and the rule `(float_fact ROW TYPES...)`.
CPPL_TEST(evidence_over_floats_reads_back_and_rechecks) {
    const Type f64 = Type::floating(kernel::FloatFormat::Binary64);
    const auto var = [](std::uint32_t index) {
        return Term::variable(kernel::VarIndex{index});
    };
    const auto sum = [&](Term a, Term b) {
        return Term::float_primitive(kernel::FloatOp::FAdd, f64, {std::move(a), std::move(b)});
    };
    const Proposition commutes = Proposition::for_all(
        f64, Proposition::for_all(f64, Proposition::equality(f64, sum(var(1), var(0)), sum(var(0), var(1)))));
    const Term one = Term::float_literal(kernel::FloatFormat::Binary64, 0x3FF0'0000'0000'0000U);
    const Term two = Term::float_literal(kernel::FloatFormat::Binary64, 0x4000'0000'0000'0000U);

    artifact::EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    document.obligations.push_back(obligation("0000000000000001", commutes, ProofTerm::float_fact(0, {f64})));
    document.obligations.push_back(
        obligation("0000000000000002", Proposition::equality(f64, sum(one, one), two), ProofTerm::reflexivity()));

    const std::string text = artifact::write_evidence(document);
    CPPL_CHECK(text.find("(float_fact 0 (float binary64))") != std::string::npos);
    CPPL_CHECK(text.find("(fprim fadd (float binary64) (flit binary64 4607182418800017408)") != std::string::npos);
    const auto read = artifact::read_evidence(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(artifact::write_evidence(*read), text);
    CPPL_CHECK(artifact::recheck(*read).passed());

    // Another row, another format or a non-canonical literal is rejected; an
    // unknown format or primitive is refused unread.
    CPPL_CHECK(recheck_text(replaced(text, "(float_fact 0 (float binary64))", "(float_fact 1 (float binary64))"))
                   .obligations[0]
                   .status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(recheck_text(replaced(text, "(float_fact 0 (float binary64))", "(float_fact 0 (float binary32))"))
                   .obligations[0]
                   .status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(recheck_text(replaced(text, "4611686018427387904", "9221120237041090561")).obligations[1].status ==
               artifact::RecheckStatus::Rejected);
    CPPL_CHECK(refused_saying(replaced(text, "(float_fact 0 (float binary64))", "(float_fact 0 (float binary16))"),
                              "unknown float format 'binary16'"));
    CPPL_CHECK(refused_saying(replaced(text, "(fprim fadd (float binary64) (flit", "(fprim fma (float binary64) (flit"),
                              "unknown float primitive 'fma'"));
}

// The rule of RFC 0033, `(int_fact ROW TYPES...)`: a row of the integer lemma
// table reads back and rechecks; another row or another type is rejected by
// the kernel, and a row with no type names nothing.
CPPL_TEST(evidence_over_the_integer_table_reads_back_and_rechecks) {
    const Type i64{kernel::IntType{64, kernel::Signedness::Signed}};
    const std::optional<Proposition> row = kernel::int_row(4, std::vector<Type>{i64});
    CPPL_CHECK(row.has_value());

    artifact::EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    document.obligations.push_back(obligation("0000000000000001", *row, ProofTerm::int_fact(4, {i64})));

    const std::string text = artifact::write_evidence(document);
    CPPL_CHECK(text.find("(int_fact 4 (int 64 s))") != std::string::npos);
    const auto read = artifact::read_evidence(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(artifact::write_evidence(*read), text);
    CPPL_CHECK(artifact::recheck(*read).passed());

    CPPL_CHECK(
        recheck_text(replaced(text, "(int_fact 4 (int 64 s))", "(int_fact 5 (int 64 s))")).obligations[0].status ==
        artifact::RecheckStatus::Rejected);
    CPPL_CHECK(
        recheck_text(replaced(text, "(int_fact 4 (int 64 s))", "(int_fact 4 (int 32 s))")).obligations[0].status ==
        artifact::RecheckStatus::Rejected);
    CPPL_CHECK(
        recheck_text(replaced(text, "(int_fact 4 (int 64 s))", "(int_fact 4 (int 64 u))")).obligations[0].status ==
        artifact::RecheckStatus::Rejected);
    CPPL_CHECK(recheck_text(replaced(text, "(int_fact 4 (int 64 s))", "(int_fact 4)")).obligations[0].status ==
               artifact::RecheckStatus::Rejected);
}

CPPL_TEST(a_changed_literal_is_rejected_by_the_kernel) {
    const std::string text = replaced(artifact::write_evidence(accepted()), "(lit 32 u 5)", "(lit 32 u 6)");
    const artifact::Recheck result = recheck_text(text);
    CPPL_CHECK(result.obligations[0].status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(!result.obligations[0].detail.empty());
    CPPL_CHECK(result.obligations[1].status == artifact::RecheckStatus::ProvenRelative);
    CPPL_CHECK(!result.passed());
}

CPPL_TEST(a_swapped_hypothesis_is_rejected_by_the_kernel) {
    const std::string text = replaced(artifact::write_evidence(accepted()), "(hyp 0)", "(hyp 1)");
    const artifact::Recheck result = recheck_text(text);
    CPPL_CHECK(result.obligations[1].status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(!result.passed());
}

CPPL_TEST(a_withheld_or_reordered_premise_is_rejected_by_the_kernel) {
    artifact::EvidenceDocument withheld = accepted();
    withheld.obligations[1].premises.erase(withheld.obligations[1].premises.begin());
    CPPL_CHECK(artifact::recheck(withheld).obligations[1].status == artifact::RecheckStatus::Rejected);

    artifact::EvidenceDocument reordered = accepted();
    std::swap(reordered.obligations[1].premises[0], reordered.obligations[1].premises[1]);
    CPPL_CHECK(artifact::recheck(reordered).obligations[1].status == artifact::RecheckStatus::Rejected);
}

// A premise is named in the verdict of every claim resting on it, so one with
// no name is malformed: the reader refuses the document, and a document built
// in memory has that obligation rejected.
CPPL_TEST(a_premise_with_no_name_is_refused) {
    artifact::EvidenceDocument document = accepted();
    document.obligations[1].premises[0].name.clear();
    CPPL_CHECK(refused_saying(artifact::write_evidence(document), "a premise has no name"));
    const artifact::Recheck result = artifact::recheck(document);
    CPPL_CHECK(result.obligations[1].status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(result.obligations[1].detail == "a premise it rests on has no name");
    CPPL_CHECK(result.obligations[0].status == artifact::RecheckStatus::Proven);
    CPPL_CHECK(!result.passed());
}

// Evidence may list any premise, even the claim's own false goal, and the
// kernel then accepts the proof that uses it: such a claim is only ever proven
// relative to that premise, never plainly.
CPPL_TEST(a_claim_resting_on_its_own_goal_is_only_relative) {
    artifact::EvidenceDocument document = accepted();
    const Proposition goal = sum_is(2, 2, 5);
    artifact::EvidenceObligation circular =
        obligation("0000000000000004", goal,
                   ProofTerm::implication_introduction(goal, ProofTerm::hypothesis(kernel::HypothesisIndex{0})));
    circular.premises = {{"the goal itself", goal}};
    document.obligations.push_back(std::move(circular));
    const artifact::Recheck result = recheck_text(artifact::write_evidence(document));
    CPPL_CHECK(result.obligations[3].status == artifact::RecheckStatus::ProvenRelative);
    CPPL_CHECK(result.passed());

    document.obligations[3].premises.clear();
    CPPL_CHECK(artifact::recheck(document).obligations[3].status == artifact::RecheckStatus::Rejected);
}

CPPL_TEST(a_proof_is_never_read_as_trusted_and_an_assumption_never_as_proven) {
    artifact::EvidenceDocument document = accepted();
    document.obligations[2].premises = document.obligations[1].premises;
    const artifact::Recheck result = artifact::recheck(document);
    CPPL_CHECK(result.obligations[2].status == artifact::RecheckStatus::Rejected);
    CPPL_CHECK(!result.passed());
}

// SPEC: TRUSTED-001, TRUSTED-004, TRUSTED-005. A false assumption can
// stand under its own name. An open or ill-typed proposition cannot.
CPPL_TEST(explicit_assumptions_are_named_closed_and_well_typed) {
    auto document = accepted();
    auto& assumption = document.obligations.back();
    const auto checked = [&] {
        return recheck_text(artifact::write_evidence(document));
    };
    assumption.goal = Proposition::falsity();
    CPPL_CHECK(checked().obligations.back().status == artifact::RecheckStatus::Trusted);
    const auto x = Term::variable(kernel::VarIndex{0});
    const auto equation = Proposition::equality(u32(), x, number(3));
    assumption.goal = Proposition::for_all(u32(), equation);
    CPPL_CHECK(checked().obligations.back().status == artifact::RecheckStatus::Trusted);
    const auto rejected = [&] {
        const auto replay = checked();
        CPPL_CHECK(!replay.passed());
        CPPL_CHECK(!replay.obligations.back().detail.empty());
        CPPL_CHECK(replay.obligations.back().status == artifact::RecheckStatus::Rejected);
    };
    assumption.goal = equation;
    rejected();
    assumption.goal = Proposition::for_all(Type{kernel::kBoolean}, equation);
    rejected();
    assumption.goal = Proposition::equality(u32(), Term::call(kernel::DefId{99}, {}), number(0));
    rejected();
    assumption.goal = sum_is(1, 1, 2);
    CPPL_CHECK(checked().obligations.back().status == artifact::RecheckStatus::Trusted);
    assumption.subject.clear();
    rejected();
}

// SPEC: TRUSTED-002, PROOF-002. Premises are siblings on the wire and
// nested implications during replay. Both the goal and each premise
// must fit under exactly the implications that enclose it.
CPPL_TEST(replay_depth_includes_the_implications_of_flat_premises) {
    auto document = accepted();
    auto& relative = document.obligations[1];
    const auto empty = Proposition::falsity();
    relative.goal = empty;
    relative.premises.assign(128, {"premise", empty});
    auto proof = ProofTerm::hypothesis(kernel::HypothesisIndex{127});
    for (std::size_t i = 0; i < relative.premises.size(); ++i)
        proof = ProofTerm::implication_introduction(empty, std::move(proof));
    relative.proof = std::move(proof);
    const auto replay = recheck_text(artifact::write_evidence(document));
    CPPL_CHECK(replay.passed());
    CPPL_CHECK(replay.obligations[1].status == artifact::RecheckStatus::ProvenRelative);

    const auto text = [&] {
        return artifact::write_evidence(document);
    };
    relative.proof = ProofTerm::reflexivity();
    relative.premises.assign(artifact::kMaxEvidenceDepth - 1, {"premise", empty});
    CPPL_CHECK(artifact::read_evidence(text()).has_value());
    relative.goal = Proposition::implication(empty, empty);
    CPPL_CHECK(refused_saying(text(), "goal under its premises"));
    relative.goal = empty;
    relative.premises.front().proposition = Proposition::implication(empty, empty);
    CPPL_CHECK(artifact::read_evidence(text()).has_value());
    relative.premises.back().proposition = Proposition::implication(empty, empty);
    CPPL_CHECK(refused_saying(text(), "premise under its implications"));
    // The deepest branch need not be the last one read.
    relative.premises.pop_back();
    relative.goal = Proposition::implication(Proposition::implication(empty, empty), empty);
    CPPL_CHECK(refused_saying(text(), "goal under its premises"));
    relative.goal = empty;
    relative.premises.assign(artifact::kMaxEvidenceDepth, {"premise", empty});
    CPPL_CHECK(refused_saying(text(), "goal under its premises"));
    CPPL_CHECK(artifact::recheck(document).obligations[1].detail.find("too many premises") != std::string::npos);
}

CPPL_TEST(evidence_for_another_kernel_or_core_is_refused_whole) {
    artifact::EvidenceDocument kernel_mismatch = accepted();
    kernel_mismatch.kernel = "cppl-kernel-0.0.0";
    const artifact::Recheck refused = artifact::recheck(kernel_mismatch);
    CPPL_CHECK(refused.refused.value_or(std::string{}).find("kernel 'cppl-kernel-0.0.0'") != std::string::npos);
    CPPL_CHECK(refused.obligations.empty());
    CPPL_CHECK(!refused.passed());

    artifact::EvidenceDocument core_mismatch = accepted();
    core_mismatch.core = "cppl-core-0.0.0";
    CPPL_CHECK(artifact::recheck(core_mismatch).refused.has_value());
}

CPPL_TEST(a_definition_the_kernel_refuses_refuses_the_document) {
    artifact::EvidenceDocument duplicated = accepted();
    duplicated.definitions.push_back(add());
    CPPL_CHECK(artifact::recheck(duplicated).refused.has_value());

    artifact::EvidenceDocument dangling = accepted();
    dangling.definitions[0].body = Term::call(kernel::DefId{7}, {});
    CPPL_CHECK(artifact::recheck(dangling).refused.has_value());

    artifact::EvidenceDocument missing = accepted();
    missing.definitions.clear();
    const artifact::Recheck result = artifact::recheck(missing);
    CPPL_CHECK(!result.refused.has_value());
    CPPL_CHECK(result.obligations[0].status == artifact::RecheckStatus::Rejected);
}

// SPEC: SCHEMA-001, SCHEMA-002, SCHEMA-066, SCHEMA-067, SCHEMA-068.
CPPL_TEST(typed_replay_checks_the_telescope_and_the_actual_structural_proof) {
    const std::string statement = "schema1 (law 0 (context 0 (prop 0)) (given 0 (ref 0)) (ref 0) (direct 0))";
    const auto claim = artifact::reduce_schema(statement, {});
    CPPL_CHECK(claim.has_value());
    CPPL_CHECK_EQ(artifact::encode_schema(claim->statement), statement);
    const auto token = Type::value("cppl:typed-law-atom");
    const auto atom = Proposition::equality(token, Term::variable({1}), Term::variable({0}));
    auto document = accepted();
    document.definitions.clear();
    document.obligations.resize(1);
    auto& law = document.obligations.front();
    law.schema = statement;
    law.origin = "law proposition";
    law.subject = "identity";
    law.id = "typed:" + claim->identity;
    law.goal = claim->goal;
    law.proof = ProofTerm::forall_introduction(
        token,
        ProofTerm::forall_introduction(token, ProofTerm::implication_introduction(atom, ProofTerm::hypothesis({0}))));
    CPPL_CHECK(artifact::recheck(document).passed());
    const kernel::Context context;
    const auto identity = artifact::evidence_identity(context, law);
    auto other = law;
    other.schema = replaced(statement, "(context 0", "(context 0 (prop 0)");
    const auto variant = artifact::reduce_schema(other.schema, {});
    CPPL_CHECK(variant && variant->goal == law.goal);
    other.id = "typed:" + variant->identity;
    const auto distinct = artifact::evidence_identity(context, other);
    CPPL_CHECK(identity && distinct && identity->digest != distinct->digest);
    const auto text = artifact::write_evidence(document);
    const auto decoded = artifact::read_evidence(text);
    CPPL_CHECK(decoded && artifact::recheck(*decoded).passed());
    CPPL_CHECK_EQ(artifact::write_evidence(*decoded), text);
    for (std::size_t n = 0; n < statement.size(); ++n)
        CPPL_CHECK(!artifact::reduce_schema(statement.substr(0, n), {}));
    for (const auto& invalid : {"(ref 1)", "(ref 0 (ref 0))", "(ref 00)", "(ref -1)", "(ref 18446744073709551616)",
                                "(bogus 0)", "(call 0)", "(sort 0)"})
        CPPL_CHECK(!artifact::reduce_schema(
            replaced(statement, "(given 0 (ref 0))", std::string("(given 0 ") + invalid + ")"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "(prop 0)", "(rigid 0)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "(direct 0)", "(forall_elim 0)"), {}));
    auto damaged = document;
    damaged.obligations[0].id += "0";
    CPPL_CHECK(!artifact::recheck(damaged).passed());
    damaged = document;
    damaged.obligations[0].schema.clear();
    CPPL_CHECK(!artifact::recheck(damaged).passed());
    damaged = document;
    damaged.obligations[0].proof.reset();
    CPPL_CHECK(!artifact::recheck(damaged).passed());
    damaged = document;
    damaged.obligations[0].goal = Proposition::implication(atom, atom);
    CPPL_CHECK(!artifact::recheck(damaged).passed());
    CPPL_CHECK(!artifact::uniform_schema_proof(atom, ProofTerm::reflexivity()));
    CPPL_CHECK(!artifact::uniform_schema_proof(claim->goal, ProofTerm::hypothesis({0})));
    law.proof = ProofTerm::forall_introduction(
        token,
        ProofTerm::forall_introduction(token, ProofTerm::implication_introduction(atom, ProofTerm::hypothesis({1}))));
    CPPL_CHECK(!artifact::recheck(document).passed());
}

CPPL_TEST(typed_levels_are_scoped_and_substitute_checked_natural_offsets) {
    const std::string statement =
        "schema1 (law 0 (context 0 (level 0) (sort 1 (base 0))) (given 0) (top 0) (direct 0))";
    const auto first = artifact::reduce_schema(statement, {});
    CPPL_CHECK(first.has_value());
    for (const auto& invalid : {"(base 1)", "(base 2)", "(ref 0)", "(base 0) (base 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "(base 0)", invalid), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "(level 0)", "(prop 0)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "sort 1", "sort 256"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(statement, "(top 0)", "(eq 0 (ref 0) (ref 0))"), {}));
    const auto use =
        replaced(statement, "(direct 0)", "(forall_elim 0 (d" + first->identity + " 0) (numeral 254) (sort 254))");
    CPPL_CHECK(artifact::reduce_schema(use, {*first}));
    for (const auto& bad : {"(sort 253)", "(sort 255)", "(sort 254 (base 0))", "(ref 0)", "(natural 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(sort 254)", bad), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "numeral 254", "numeral 255"), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "numeral 254", "numeral 256"), {*first}));
}

CPPL_TEST(typed_application_reconstructs_a_simultaneous_substitution_without_capture) {
    const auto first = artifact::reduce_schema(
        "schema1 (law 0 (context 0 (sort 0) (rigid 0)) (given 0) (all 0 (rigid 0) (eq 0 (ref 1) (ref 2))) (direct 0))",
        {});
    CPPL_CHECK(first.has_value());
    const std::string use =
        "schema1 (law 0 (context 0 (sort 0) (rigid 0) (rigid 0)) (given 0) (all 0 (rigid 0) (eq 0 (ref 2) (ref 3))) "
        "(forall_elim 0 (d" +
        first->identity + " 0) (ref 2)))";
    // Reduction alone is not a verdict. The deliberately open first goal
    // above has no proof. Only this test passes an unchecked prefix.
    CPPL_CHECK(artifact::reduce_schema(use, {*first}));
    CPPL_CHECK(!artifact::reduce_schema(use, {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(ref 3)", "(ref 2)"), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "forall_elim 0", "forall_elim 1"), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, first->identity, std::string(64, '0')), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(sort 0)", "(sort 1)"), {*first}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(ref 2)))", "(ref 1)))"), {*first}));
}

CPPL_TEST(typed_beta_preserves_the_outer_slot_and_both_actuals_under_a_quantifier) {
    const auto prior = artifact::reduce_schema(
        "schema1 (law 0 (context 0 (fn 0 (natural 0) (natural 0) (natural 0)) (natural 0)) (given 0) "
        "(all 0 (natural 0) (eq 0 (call 0 (ref 1) (ref 2)) (call 0 (ref 1) (ref 2)))) (direct 0))",
        {});
    CPPL_CHECK(prior.has_value());
    // At depth two, pair(a,b) = combine(b,a,captured). Its parameters
    // move under the caller's quantifier. The captured slot stays at 1.
    const std::string use =
        "schema1 (law 0 (context 0 (fn 0 (natural 0) (natural 0) (natural 0) (natural 0)) (natural 0)) "
        "(given 0) (all 0 (natural 0) (eq 0 (call 0 (ref 2) (ref 1) (ref 1)) (call 0 (ref 2) (ref 1) (ref 1)))) "
        "(forall_elim 0 (d" +
        prior->identity +
        " 0) (lambda 0 (params 0 (natural 0) (natural 0)) (call 0 (ref 3) (ref 2) (ref 1))) (ref 1)))";
    CPPL_CHECK(artifact::reduce_schema(use, {*prior}));
    for (const auto& bad : {"(ref 2) (ref 3) (ref 1)", "(ref 3) (ref 2) (ref 3)", "(ref 3) (ref 2) (ref 4)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(ref 3) (ref 2) (ref 1)", bad), {*prior}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(params 0 (natural 0)", "(params 0 (integer 0)"), {*prior}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(params 0 (natural 0)", "(params 0"), {*prior}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(lambda 0", "(lambda 1"), {*prior}));
}

CPPL_TEST(typed_projections_reconstruct_field_types_in_the_declared_order) {
    const std::string source =
        "schema1 (law 0 (context 0 (sort 0) (dict 0 (name_Ops 0) (rigid 0) "
        "(field 0 (name_e 0) (rigid 0)) (field 0 (name_f 0) (fn 0 (rigid 0) (rigid 0))))) "
        "(given 0) (eq 0 (invoke 1 (field_at 1) (member 1 (field_at 0))) (member 1 (field_at 0))) (direct 0))";
    CPPL_CHECK(artifact::reduce_schema(source, {}));
    for (const auto& bad : {"(field_at 0)", "(field_at 2)", "(field_at 18446744073709551615)", "(ref 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(field_at 1)", bad), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(name_e 0)", "(name_f 0)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(sort 0)", "(sort 1)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(invoke 1", "(invoke 0"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(fn 0 (rigid 0)", "(fn 0 (natural 0)"), {}));
}

CPPL_TEST(typed_domains_preserve_order_and_distinguish_named_evidence_from_terms) {
    const std::string source = "schema1 (law 0 (context 0 (seq 0 (integer 0)) (natural 0) (natural 0)) "
                               "(given 0 (named 0 (lt 0 (ref 1) (size 0 (ref 0))))) "
                               "(eq 0 (at 0 (ref 0) (ref 1) (witness 0)) (int_lit 0)) (direct 0))";
    CPPL_CHECK(artifact::reduce_schema(source, {}));
    for (const auto* bad : {"(witness 1)", "(witness 0 (top 0))", "(ref 1)", "(lt 0 (ref 1) (size 0 (ref 0)))"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(witness 0)", bad), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(lt 0 (ref 1)", "(lt 0 (ref 2)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(
        replaced(source, "(named 0 (lt 0 (ref 1) (size 0 (ref 0))))", "(lt 0 (ref 1) (size 0 (ref 0)))"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(seq 0 (integer 0))", "(seq 0 (prop 0))"), {}));
    const std::string pair = "schema1 (law 0 (context 0 (sigma 0 (natural 0) (sized 0 (integer 0) (local 0)))) "
                             "(given 0) (eq 0 (size 0 (snd 0 (ref 0))) (fst 0 (ref 0))) (direct 0))";
    CPPL_CHECK(artifact::reduce_schema(pair, {}));
    for (const auto* bad : {"(local 1)", "(ref 0)", "(local 0 (top 0))", "(int_lit 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(pair, "(local 0)", bad), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(pair, "(sigma 0", "(subtype 0"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(pair, "(snd 0", "(fst 0"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(pair, "(sized 0", "(map 0"), {}));
}

CPPL_TEST(typed_transport_requires_the_original_ordered_indices_and_a_checked_lift) {
    const std::string source =
        "schema1 (law 0 (context 0 (natural 0) (natural 0) (sized 0 (integer 0) (ref 0))) "
        "(given 0 (named 0 (eq 0 (ref 0) (ref 1)))) "
        "(eq 0 (size 0 (down 0 (up 0 (transport 0 (ref 2) (ref 1) (witness 0)) (numeral 0) (numeral 1)) "
        "(numeral 0) (numeral 1))) (ref 1)) (direct 0))";
    CPPL_CHECK(artifact::reduce_schema(source, {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(eq 0 (ref 0) (ref 1))", "(eq 0 (ref 1) (ref 0))"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(integer 0) (ref 0)", "(integer 0) (ref 1)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(numeral 1)) (", "(numeral 2)) ("), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(witness 0)) (numeral 0)", "(witness 0)) (numeral 1)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(numeral 1)) (", "(numeral 0)) ("), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(context 0 (natural 0)", "(context 0 (integer 0)"), {}));
}

CPPL_TEST(typed_dependent_calls_recheck_domains_and_result_at_the_actual_index) {
    const std::string source = "schema1 (law 0 (context 0 (family 0 (natural 0)) "
                               "(pi 0 (natural 0) (fiber 0 (local 0)) (sized 0 (integer 0) (local 0))) "
                               "(natural 0) (natural 0) (fiber 0 (ref 2))) (given 0) "
                               "(eq 0 (size 0 (call 1 (ref 2) (ref 4))) (ref 2)) (direct 0))";
    const auto claim = artifact::reduce_schema(source, {});
    CPPL_CHECK(claim);
    for (const auto* bad : {"(fiber 0 (ref 3))", "(fiber 1 (ref 2))", "(fiber 0)", "(integer 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(fiber 0 (ref 2))", bad), {}));
    for (const auto* bad : {"(local 1)", "(ref 1)", "(local 0 (top 0))"})
        CPPL_CHECK(!artifact::reduce_schema(
            replaced(source, "(fiber 0 (local 0))", std::string("(fiber 0 ") + bad + ")"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(family 0 (natural 0))", "(family 0 (integer 0))"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(call 1 (ref 2)", "(call 1 (ref 3)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(call 1 (ref 2)", "(call 1"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(sized 0 (integer 0) (local 0))", "(prop 0)"), {}));
    const auto use = replaced(source, "(direct 0)",
                              "(forall_elim 0 (d" + claim->identity + " 0) (ref 0) (ref 1) (ref 2) (ref 3) (ref 4))");
    CPPL_CHECK(artifact::reduce_schema(use, {*claim}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(ref 0) (ref 1)", "(ref 1) (ref 0)"), {*claim}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(use, "(ref 2) (ref 3)", "(ref 3) (ref 2)"), {*claim}));
}

CPPL_TEST(typed_existential_introduction_needs_an_actual_in_the_required_domain) {
    auto doc = accepted();
    doc.definitions.clear();
    doc.obligations.resize(1);
    auto& law = doc.obligations.front();
    law.origin = "law proposition";
    law.subject = "inhabited";
    const auto set_statement = [&](const std::string& context) {
        law.schema = "schema1 (law 0 (context 0 (sort 0) " + context +
                     ") (given 0) (some 0 (rigid 0) (eq 0 (ref 2) (ref 2))) (direct 0))";
        const auto claim = artifact::reduce_schema(law.schema, {});
        CPPL_CHECK(claim);
        law.goal = claim->goal;
        law.id = "typed:" + claim->identity;
    };
    const auto token = Type::value("cppl:typed-law-atom");
    const auto proof = [&](bool right) {
        return ProofTerm::forall_introduction(
            token,
            ProofTerm::forall_introduction(
                token,
                ProofTerm::disjunction_introduction(
                    ProofTerm::implication_introduction(Proposition::falsity(), ProofTerm::hypothesis({0})), right)));
    };
    set_statement("(rigid 0)");
    law.proof = proof(true);
    CPPL_CHECK(artifact::recheck(doc).passed());
    law.proof = proof(false);
    CPPL_CHECK(!artifact::recheck(doc).passed());
    law.proof = proof(true);
    set_statement("(integer 0)");
    CPPL_CHECK(!artifact::recheck(doc).passed());
    set_statement("(sort 0)");
    CPPL_CHECK(!artifact::recheck(doc).passed());
    CPPL_CHECK(!artifact::reduce_schema(replaced(law.schema, "(some 0", "(some 1"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(law.schema, "(some 0 (rigid 0)", "(some 0 (prop 0)"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(law.schema, "(eq 0 (ref 2)", "(eq 0 (ref 3)"), {}));
}

CPPL_TEST(typed_definitions_check_the_whole_body_before_a_call_erases_an_arm) {
    const std::string source =
        "schema1 (law 0 (context 0 (integer 0)) (given 0) (eq 0 (use 0 (ref 0)) (ref 0)) (direct 0) "
        "(definitions 0 (definition 0 (name_select 0) (context 0 (integer 0)) (integer 0) "
        "(choice 0 (top 0) (ref 0) (int_lit 0)))))";
    const auto claim = artifact::reduce_schema(source, {});
    CPPL_CHECK(claim);
    for (const auto* bad : {"(nat_lit 0)", "(ref 1)", "(use 0 (ref 0))", "(top 0)"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(int_lit 0)", bad), {}));
    for (const auto* bad : {"(use 1 (ref 0))", "(use 0)", "(ref 0)", "(use 0 (nat_lit 0))"})
        CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(use 0 (ref 0))", bad), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(integer 0) (choice", "(natural 0) (choice"), {}));
    CPPL_CHECK(!artifact::reduce_schema(replaced(source, "(name_select 0)", "(name_select 1)"), {}));
    auto other = artifact::reduce_schema(replaced(source, "(int_lit 0)", "(int_lit 1)"), {});
    CPPL_CHECK(other && other->goal == claim->goal && other->identity != claim->identity);
    // Both sides have type @N at this call. The definition fails for arbitrary A.
    CPPL_CHECK(!artifact::reduce_schema(
        "schema1 (law 0 (context 0) (given 0) (eq 0 (use 0 (natural 0)) (nat_lit 0)) (direct 0) "
        "(definitions 0 (definition 0 (name_invalid 0) (context 0 (sort 0)) (rigid 0) (nat_lit 0))))",
        {}));
}
