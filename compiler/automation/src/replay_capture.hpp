#pragma once

// Optional test observation of final native judgments, never proof search or
// a second authority. Nothing is enabled in a normal compiler build.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/obligations/obligation.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>

namespace cppl::automation::detail {
class ReplayCapture {
  public:
    explicit ReplayCapture(const obligations::Program& program);
    void candidate(const obligations::Obligation& obligation,
                   const std::vector<obligations::TrustedPremise>& premises,
                   const kernel::ProofTerm& proof, bool accepted);
    void trusted(const obligations::Obligation& obligation);
    void no_candidate(const obligations::Obligation& obligation);
    void finish();

  private:
    void mark(const obligations::Obligation& obligation);
    void add(artifact::EvidenceObligation entry, std::string status);
    void flush();
    const obligations::Program& program_;
    std::filesystem::path directory_;
    artifact::EvidenceDocument document_;
    std::vector<std::string> statuses_;
    std::string observations_;
    std::ofstream inputs_;
    std::string input_context_;
    bool input_context_dirty_ = true;
    std::string phase_ = "NATIVE";
    std::size_t observation_index_ = 0;
    std::size_t observed_ = 0;
    std::size_t skipped_ = 0;
    std::size_t candidates_ = 0;
    std::size_t trusted_ = 0;
    std::size_t written_checks_ = 0;
    std::size_t auxiliary_checks_ = 0;
    std::size_t batches_ = 0;
};
} // namespace cppl::automation::detail
