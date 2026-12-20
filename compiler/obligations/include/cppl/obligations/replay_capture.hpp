#pragma once

// Optional test observation of final native judgments, never proof search or
// a second authority. Nothing is enabled in a normal compiler build.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::obligations {
class ReplayCapture {
  public:
    ReplayCapture(const kernel::Context& context, std::span<const Obligation> obligations);
    void written(const WrittenProof& proof, bool accepted);
    void candidate(const obligations::Obligation& obligation, const std::vector<obligations::TrustedPremise>& premises,
                   const kernel::ProofTerm& proof, bool accepted);
    void trusted(const obligations::Obligation& obligation);
    void no_candidate(const obligations::Obligation& obligation);
    void composed(std::string_view origin, const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                  const source::SourceLocation& location, bool accepted);
    void finish();

  private:
    struct Batch {
        std::vector<artifact::EvidenceObligation> entries;
        std::vector<std::string> statuses;
        std::string wire;
        std::string expected;
        std::size_t rows = 0;
        std::size_t bytes = 0;
        std::size_t count = 0;
    };
    void mark(const obligations::Obligation& obligation);
    void add(artifact::EvidenceObligation entry, std::string status);
    void enqueue(Batch& batch, artifact::EvidenceObligation entry, std::string status, const std::string& wire);
    void record_composition_input(const std::string& wire);
    void append_composition_inputs();
    void flush(Batch& batch);
    void write_batch(Batch& batch);
    void finish_composition();
    std::span<const Obligation> obligations_;
    std::filesystem::path directory_;
    artifact::EvidenceDocument document_;
    Batch native_;
    Batch composed_;
    std::string observations_;
    std::string composed_observations_;
    std::ofstream inputs_;
    std::ofstream composed_inputs_;
    std::string pending_inputs_;
    std::string verification_context_;
    std::size_t composed_checks_ = 0;
    bool context_recorded_ = false;
    std::string phase_ = "NATIVE";
    std::size_t observation_index_ = 0;
    std::size_t observed_ = 0;
    std::size_t skipped_ = 0;
    std::size_t candidates_ = 0;
    std::size_t trusted_ = 0;
    std::size_t written_checks_ = 0;
    std::size_t auxiliary_checks_ = 0;
};
} // namespace cppl::obligations
