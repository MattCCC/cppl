// SPEC: PROOF-001, ARITH-006, DEFINEDBEHAVIOR-001, TRUSTED-002, STATUS-002.
// A positive control for the kernel, arithmetic certificates and evidence
// reader. Build an actual proof with a known conclusion on every input, even
// when the stored evidence corpus belongs to a previous kernel version.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/fuzz.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace a = cppl::artifact;
namespace k = cppl::kernel;
using cppl::testing::fuzz::require;

struct Domain {
    std::uint16_t width;
    std::int64_t largest;
};

constexpr std::array domains{
    Domain{8, std::numeric_limits<std::int8_t>::max()}, Domain{16, std::numeric_limits<std::int16_t>::max()},
    Domain{32, std::numeric_limits<std::int32_t>::max()}, Domain{64, std::numeric_limits<std::int64_t>::max()}};

enum class Shape : std::uint8_t { Sum, Split, Cases };

// x <= bound entails x < bound + 1 and makes x + delta representable,
// where bound = largest - delta. Constraints 0 and 1 are the signed range,
// 2 is the premise. Every branch closes by a positive scaled sum.
k::ArithmeticCertificate certificate(Shape shape, std::int64_t bound, k::Wide scale) {
    const auto sum = [scale](std::uint32_t first, std::uint32_t second) {
        return k::ArithmeticCertificate{k::FarkasSum{{{first, scale}, {second, scale}}}};
    };
    using Branch = k::Box<k::ArithmeticCertificate>;
    if (shape == Shape::Cases) {
        // The negation of add_fits has two alternatives. Each appends row 3.
        return k::ArithmeticCertificate{k::DisjunctionCases{0, Branch{sum(0, 3)}, Branch{sum(2, 3)}}};
    }
    // Row 3 is x >= bound + 1. Splitting on x <= bound appends row 4.
    if (shape == Shape::Split) {
        return k::ArithmeticCertificate{k::IntegerSplit{{{0, 1}}, -bound, Branch{sum(3, 4)}, Branch{sum(2, 4)}}};
    }
    return sum(2, 3);
}

a::EvidenceObligation theorem(std::span<const std::uint8_t> bytes) {
    const auto choice = [bytes](std::size_t index) -> unsigned {
        return index < bytes.size() ? bytes[index] : 0U;
    };
    const auto shape = static_cast<Shape>(choice(0) % 3U);
    const auto domain = domains.at(choice(1) % domains.size());
    const k::IntType type{domain.width, k::Signedness::Signed};
    // Even in i8 the addend is positive and representable and the bound
    // and its successor are representable. Neither subtraction can overflow.
    const std::int64_t delta = 1 + choice(2) % 127U;
    const auto bound = domain.largest - delta;
    const k::Wide scale = 1 + choice(3);
    const auto test = [type](k::PrimOp operation, std::int64_t argument) {
        const auto expression =
            k::Term::primitive(operation, type, {k::Term::variable(k::VarIndex{0}), k::Term::literal(type, argument)});
        return k::Proposition::equality(k::Type{k::kBoolean}, expression, k::Term::literal(k::kBoolean, 1));
    };
    const auto premise = test(k::PrimOp::LessEqual, bound);
    const auto conclusion = shape == Shape::Cases ? test(k::PrimOp::AddFits, delta) : test(k::PrimOp::Less, bound + 1);
    std::vector<k::ArithmeticFact> facts;
    facts.push_back({premise, k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{0})}});
    auto proof = k::ProofTerm::linear_arithmetic(std::move(facts), certificate(shape, bound, scale));
    a::EvidenceObligation result;
    result.id = "closed";
    result.subject = "bound";
    result.goal = k::Proposition::for_all(k::Type{type}, k::Proposition::implication(premise, conclusion));
    result.proof = k::ProofTerm::forall_introduction(k::Type{type},
                                                     k::ProofTerm::implication_introduction(premise, std::move(proof)));
    return result;
}

bool proves(const k::Proposition& goal, const k::ProofTerm& proof) {
    const k::Context context;
    const auto direct = k::check(context, goal, proof, {});
    return direct && direct->matches_context(context) && direct->proposition() == goal;
}

void round_trip(const a::EvidenceObligation& closed) {
    require(closed.proof && proves(closed.goal, *closed.proof),
            "the generated arithmetic theorem has a kernel proof in this context");

    // The same statement can be assumed or derived relative to an assumption.
    // Neither route can inherit the unconditional status of the first proof.
    a::EvidenceObligation assumed;
    assumed.id = "assumption";
    assumed.subject = "given";
    assumed.goal = closed.goal;
    a::EvidenceObligation relative;
    relative.id = "relative";
    relative.subject = "by premise";
    relative.goal = closed.goal;
    relative.premises.push_back({assumed.subject, assumed.goal});
    relative.proof =
        k::ProofTerm::implication_introduction(assumed.goal, k::ProofTerm::hypothesis(k::HypothesisIndex{0}));
    const a::EvidenceDocument document{
        std::string(k::kKernelVersion), std::string(k::kFormalCoreVersion), {}, {closed, assumed, relative}};
    const auto encoded = a::write_evidence(document);
    const auto decoded = a::read_evidence(encoded);
    require(decoded && a::write_evidence(*decoded) == encoded, "generated evidence has one canonical spelling");
    require(decoded->obligations.size() == document.obligations.size(), "all obligations survive the round trip");
    for (std::size_t i = 0; i < document.obligations.size(); ++i) {
        const auto& before = document.obligations[i];
        const auto& after = decoded->obligations[i];
        require(before.id == after.id && before.subject == after.subject && before.goal == after.goal &&
                    before.proof == after.proof && before.premises.size() == after.premises.size(),
                "the reader preserves each subject, goal, proof and certificate");
    }
    const auto& premise = decoded->obligations.back().premises.front();
    require(premise.name == assumed.subject && premise.proposition == assumed.goal, "the named premise survives");
    using Status = a::RecheckStatus;
    const auto verdict = a::recheck(*decoded);
    require(verdict.passed() && verdict.obligations.size() == 3 && verdict.obligations[0].status == Status::Proven &&
                verdict.obligations[1].status == Status::Trusted &&
                verdict.obligations[2].status == Status::ProvenRelative,
            "replay distinguishes a closed proof, an assumption and a relative proof of the same statement");
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    round_trip(theorem({data, size}));
    return 0;
}
