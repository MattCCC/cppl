#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

namespace cppl::automation {

// A proposition in scope of a proof search, and how its evidence is reached:
// the hypothesis stating it, a side of a conjunction before it in scope, or
// the conclusion of an implication before it whose premise is in scope. A
// side's evidence restates every conjunction it is taken from, so it is built
// only for what a search uses (`evidence_of`), and is the same term each time.
struct InScope {
    static constexpr std::size_t kStated = std::numeric_limits<std::size_t>::max();

    kernel::Proposition proposition;
    // The hypothesis stating it, where `from` is `kStated`.
    std::uint32_t hypothesis = 0;
    // The conjunction it is a side of, or the implication it concludes.
    std::size_t from = kStated;
    // Which side of `from` it is.
    bool right = false;
    // What proves the premise of `from`, where it concludes that implication.
    std::size_t premise = kStated;
};

using Scope = std::vector<InScope>;

// `premises`, the oldest first, each with its hypothesis and the sides of it,
// and the conclusion of every implication in scope whose premise is in scope
// exactly as stated, by implication elimination, with its sides. Each
// implication is used at most once.
[[nodiscard]] Scope scope_of(std::vector<kernel::Proposition> premises);

// The evidence for `scope[index]`.
[[nodiscard]] kernel::ProofTerm evidence_of(const Scope& scope, std::size_t index);

// A bounded elimination tree and an exact fact lookup for every proposition,
// not only equality leaves. Direct hypotheses remain the cheapest evidence.
[[nodiscard]] std::optional<kernel::ProofTerm> bounded_evidence_of(const Scope& scope, std::size_t index);
[[nodiscard]] std::optional<kernel::ProofTerm> proof_in_scope(const Scope& scope, const kernel::Proposition& goal);

// The equality leaves of `scope`, each once, by the evidence that reaches it
// through the fewest eliminations, the first of those found.
[[nodiscard]] std::vector<kernel::ArithmeticFact> facts_of(const Scope& scope);

// How many eliminations `evidence` reaches its fact through.
[[nodiscard]] std::size_t eliminations(const kernel::ProofTerm& evidence);

} // namespace cppl::automation
