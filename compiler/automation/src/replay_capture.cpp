#include "replay_capture.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_report.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "wire.hpp"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::automation::detail {
namespace {
namespace fs = std::filesystem;

void write(const fs::path& path, std::string_view text) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    if (!out || !out.write(text.data(), static_cast<std::streamsize>(text.size())))
        throw std::runtime_error("M5 capture cannot write " + path.string());
    out.close();
    if (!out)
        throw std::runtime_error("M5 capture cannot close " + path.string());
}

artifact::EvidenceObligation entry_of(const obligations::Obligation& obligation) {
    artifact::EvidenceObligation entry;
    entry.id = obligation.id.text();
    entry.origin = obligations::describe(obligation.origin);
    entry.subject = obligation.subject;
    entry.location = {obligation.range.begin.file, obligation.range.begin.line, obligation.range.begin.column};
    entry.goal = obligation.goal;
    return entry;
}

void premises_of(artifact::EvidenceObligation& entry, const std::vector<obligations::TrustedPremise>& premises) {
    for (const auto& premise : premises)
        entry.premises.push_back({premise.name, premise.proposition});
}
} // namespace

ReplayCapture::ReplayCapture(const obligations::Program& program) : program_(program) {
    const char* root = std::getenv("CPPL_REPLAY_CAPTURE_DIR");
    if (root == nullptr)
        return;
    const fs::path base(root);
    if (!base.is_absolute() || !fs::is_directory(base) || fs::is_symlink(fs::symlink_status(base)))
        throw std::runtime_error("M5 capture needs a private absolute directory");
    std::random_device random;
    for (unsigned attempt = 0; attempt < 64; ++attempt) {
        const auto candidate = base / ("verify-" + std::to_string(random()) + "-" + std::to_string(random()));
        if (fs::create_directory(candidate)) {
            directory_ = candidate;
            break;
        }
    }
    if (directory_.empty())
        throw std::runtime_error("M5 capture cannot allocate a verification record");
    // A directory without complete is an error, even if a test expected the
    // compiler process to fail. Never silently omit a partially written batch.
    document_.kernel = kernel::kKernelVersion;
    document_.core = kernel::kFormalCoreVersion;
    document_.definitions = program.context.definitions();
    inputs_.open(directory_ / "inputs", std::ios::binary | std::ios::trunc);
    if (!inputs_)
        throw std::runtime_error("M5 capture cannot open input ledger");
}

void ReplayCapture::mark(const obligations::Obligation& obligation) {
    if (observed_ >= program_.obligations.size() || &obligation != &program_.obligations[observed_])
        throw std::runtime_error("M5 capture omitted, duplicated or reordered an obligation");
    ++observed_;
}

void ReplayCapture::add(artifact::EvidenceObligation entry, std::string status) {
    // Record the exact typed context and proof-bearing input before batching.
    // A verdict-only ledger cannot detect a substituted equal-verdict claim.
    if (input_context_dirty_) {
        auto next = replay::document_context(document_);
        if (next != input_context_) {
            inputs_ << "C " << next << '\n';
            input_context_ = std::move(next);
        }
        input_context_dirty_ = false;
    }
    inputs_ << "O " << replay::document_obligation(entry) << '\n';
    if (!inputs_)
        throw std::runtime_error("M5 capture cannot write input ledger");
    observations_ += phase_ + " " + artifact::replay_report_line(status, observation_index_++, entry);
    document_.obligations.push_back(std::move(entry));
    statuses_.push_back(std::move(status));
    if (statuses_.size() == 32)
        flush();
}

void ReplayCapture::candidate(const obligations::Obligation& obligation,
                              const std::vector<obligations::TrustedPremise>& premises, const kernel::ProofTerm& proof,
                              bool accepted) {
    if (directory_.empty())
        return;
    mark(obligation);
    auto entry = entry_of(obligation);
    premises_of(entry, premises);
    entry.proof = proof;
    ++candidates_;
    add(std::move(entry), !accepted ? "REJECTED" : premises.empty() ? "PROVEN" : "RELATIVE");
}

void ReplayCapture::trusted(const obligations::Obligation& obligation) {
    if (directory_.empty())
        return;
    mark(obligation);
    ++trusted_;
    add(entry_of(obligation), "TRUSTED");
}

void ReplayCapture::no_candidate(const obligations::Obligation& obligation) {
    if (directory_.empty())
        return;
    mark(obligation);
    observations_ += phase_ + " SKIPPED " + std::to_string(observation_index_++) + " " +
                     artifact::replay_quote(obligation.id.text()) + "\n";
    ++skipped_;
}

void ReplayCapture::flush() {
    if (statuses_.empty())
        return;
    const auto text = artifact::write_evidence(document_);
    // M5 observes native judgments, not just the subset representable in
    // M6's public format. Keep the public parser's safety limits unchanged.
    // Split a large group; for a single nonrepresentable claim use the
    // existing private typed transport, never an omitted judgment.
    const bool canonical = text.size() <= artifact::kMaxEvidenceBytes && artifact::read_evidence(text).has_value();
    if (!canonical && statuses_.size() > 1) {
        auto entries = std::move(document_.obligations);
        auto statuses = std::move(statuses_);
        document_.obligations.clear();
        statuses_.clear();
        for (std::size_t i = 0; i < entries.size(); ++i) {
            document_.obligations.push_back(std::move(entries[i]));
            statuses_.push_back(std::move(statuses[i]));
            flush();
        }
        return;
    }
    const auto base = directory_ / ("batch-" + std::to_string(batches_++));
    std::string expected;
    for (std::size_t i = 0; i < statuses_.size(); ++i)
        expected += artifact::replay_report_line(statuses_[i], i, document_.obligations[i]);
    expected += "COMPLETE " + std::to_string(statuses_.size()) + "\n";
    if (canonical)
        write(base.string() + ".evidence", text);
    else
        write(base.string() + ".wire", replay::document(document_));
    write(base.string() + ".expected", expected);
    document_.obligations.clear();
    statuses_.clear();
}

void ReplayCapture::finish() {
    if (directory_.empty())
        return;
    if (observed_ != program_.obligations.size() || candidates_ + trusted_ + skipped_ != observed_)
        throw std::runtime_error("M5 capture did not account for every obligation");
    flush();
    phase_ = "WRITTEN";
    // These are the original judgments, not a second invocation of the
    // native checker. Rejected proofs never enter program.proofs, and later
    // context admission must not change the inputs that were actually seen.
    for (const auto& check : program_.replay_written_checks) {
        const auto& proof = check.proof;
        document_.definitions = check.definitions;
        input_context_dirty_ = true;
        artifact::EvidenceObligation entry;
        entry.id = "proof:" + proof.name;
        entry.origin = "direct written proof check";
        entry.subject = proof.name;
        entry.goal = proof.goal;
        entry.location = {proof.range.begin.file, proof.range.begin.line, proof.range.begin.column};
        entry.proof = proof.term;
        premises_of(entry, proof.assumptions);
        ++written_checks_;
        add(std::move(entry), !check.accepted ? "REJECTED" : proof.assumptions.empty() ? "PROVEN" : "RELATIVE");
        flush();
    }
    // Induction arms and composed callee contracts are separate, actually
    // submitted judgments, including those refused before final verification.
    // Consume this queue once so a reused Program cannot replay old checks.
    phase_ = "AUXILIARY";
    auto auxiliary = std::exchange(program_.replay_auxiliary_checks, {});
    for (const auto& check : auxiliary) {
        document_.definitions = check.definitions;
        input_context_dirty_ = true;
        artifact::EvidenceObligation entry;
        entry.id = "auxiliary:" + std::to_string(auxiliary_checks_++);
        entry.origin = check.origin;
        entry.subject = check.origin;
        entry.location = {check.location.file, check.location.line, check.location.column};
        entry.goal = check.goal;
        entry.proof = check.proof;
        add(std::move(entry), check.accepted ? "PROVEN" : "REJECTED");
        flush();
    }
    // No candidate is not a trusted assumption and is not a kernel verdict.
    // Account for these separately, including obligations refused before search.
    if (observation_index_ != observed_ + written_checks_ + auxiliary_checks_)
        throw std::runtime_error("M5 observation stream has an inconsistent length");
    // The completion marker is written last; a partial ledger never seals a call.
    inputs_.close();
    if (!inputs_)
        throw std::runtime_error("M5 capture cannot close input ledger");
    write(directory_ / "observations", observations_);
    write(directory_ / "complete", std::to_string(program_.obligations.size()) + " " + std::to_string(candidates_) +
                                       " " + std::to_string(trusted_) + " " + std::to_string(skipped_) + " " +
                                       std::to_string(written_checks_) + " " + std::to_string(auxiliary_checks_) + " " +
                                       std::to_string(batches_) + "\n");
}
} // namespace cppl::automation::detail
