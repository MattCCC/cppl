#include "replay_capture.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_report.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "wire.hpp"

#include <array>
#include <cstddef>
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
    verification_context_ = replay::document_context(document_);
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
        auto next = phase_ == "NATIVE" ? verification_context_ : replay::document_context(document_);
        if (next != input_context_) {
            inputs_ << "C " << next << '\n';
            input_context_ = std::move(next);
        }
        input_context_dirty_ = false;
    }
    const auto wire = replay::document_obligation(entry);
    inputs_ << "O " << wire << '\n';
    if (!inputs_)
        throw std::runtime_error("M5 capture cannot write input ledger");
    observations_ += phase_ + " " + artifact::replay_report_line(status, observation_index_++, entry);
    enqueue(native_, std::move(entry), std::move(status), wire);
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

// Every composition check in this verify call uses its one immutable
// program context. Keep that snapshot once, even for thousands of checks.
// Generation checks can precede later definitions and keep their own.
void ReplayCapture::composed(std::string_view origin, const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                             const source::SourceLocation& location, bool accepted) {
    if (directory_.empty())
        return;
    artifact::EvidenceObligation entry;
    entry.origin = origin;
    entry.subject = origin;
    entry.location = {location.file, location.line, location.column};
    entry.goal = goal;
    entry.proof = proof;
    const auto index = program_.replay_auxiliary_checks.size() + composed_checks_;
    entry.id = "auxiliary:" + std::to_string(index);
    const auto position = program_.obligations.size() + program_.replay_written_checks.size() + index;
    const std::string status = accepted ? "PROVEN" : "REJECTED";
    composed_observations_ += "AUXILIARY " + artifact::replay_report_line(status, position, entry);
    ++composed_checks_;
    const auto wire = replay::document_obligation(entry);
    record_composition_input(wire);
    enqueue(composed_, std::move(entry), status, wire);
}

void ReplayCapture::record_composition_input(const std::string& wire) {
    constexpr std::size_t limit = std::size_t{2} << 20U;
    if (!composed_inputs_.is_open()) {
        if (pending_inputs_.size() + wire.size() + 3 <= limit) {
            pending_inputs_ += "O ";
            pending_inputs_ += wire;
            pending_inputs_ += '\n';
            return;
        }
        composed_inputs_.open(directory_ / "composition-inputs", std::ios::binary | std::ios::trunc);
        composed_inputs_ << pending_inputs_;
        pending_inputs_.clear();
    }
    composed_inputs_ << "O " << wire << '\n';
    if (!composed_inputs_)
        throw std::runtime_error("M5 capture cannot record composition inputs");
}

void ReplayCapture::enqueue(Batch& batch, artifact::EvidenceObligation entry, std::string status,
                            const std::string& wire) {
    const auto& context = phase_ == "NATIVE" ? verification_context_ : input_context_;
    // Reuse the private typed M5 transport for large observations. This
    // avoids rebuilding and parsing the same definition trees for every
    // small group. Neither transport publishes evidence to M6.
    constexpr std::size_t large = std::size_t{256} << 10U;
    constexpr std::size_t payload = std::size_t{16} << 20U;
    if (context.size() >= large || wire.size() >= large) {
        if (context.size() + wire.size() + 4 > replay::kMaxWireBytes)
            throw std::runtime_error("M5 capture exceeds the replay wire limit");
        if (!batch.entries.empty() || batch.wire.size() + wire.size() + 4 > replay::kMaxWireBytes ||
            batch.bytes + wire.size() > payload)
            flush(batch);
        if (batch.rows == 0)
            batch.wire = context;
        batch.wire += ' ';
        batch.wire += wire;
        batch.bytes += wire.size();
        batch.expected += artifact::replay_report_line(status, batch.rows++, entry);
        return;
    }
    if (batch.rows != 0)
        flush(batch);
    // Limit live proof trees as well as their count. A single large proof
    // occupies its own batch and still goes through the same checks.
    constexpr std::size_t target = std::size_t{2} << 20U;
    if (batch.bytes + wire.size() > target)
        flush(batch);
    batch.bytes += wire.size();
    batch.entries.push_back(std::move(entry));
    batch.statuses.push_back(std::move(status));
    if (batch.entries.size() == 32 || batch.bytes >= target)
        flush(batch);
}

void ReplayCapture::flush(Batch& batch) {
    if (batch.rows != 0) {
        const auto base =
            directory_ / ((&batch == &native_ ? "batch-" : "composition-") + std::to_string(batch.count++));
        batch.wire += "))\n";
        batch.expected += "COMPLETE " + std::to_string(batch.rows) + "\n";
        write(base.string() + ".wire", batch.wire);
        write(base.string() + ".expected", batch.expected);
        batch.rows = 0;
        batch.bytes = 0;
        batch.wire.clear();
        batch.expected.clear();
        return;
    }
    if (batch.entries.empty())
        return;
    document_.obligations.swap(batch.entries);
    write_batch(batch);
    batch.bytes = 0;
}

void ReplayCapture::write_batch(Batch& batch) {
    const auto text = artifact::write_evidence(document_);
    // M5 observes native judgments, not just the subset representable in
    // M6's public format. Keep the public parser's safety limits unchanged.
    // Split a large group; for a single nonrepresentable claim use the
    // existing private typed transport, never an omitted judgment.
    const bool canonical = text.size() <= artifact::kMaxEvidenceBytes && artifact::read_evidence(text).has_value();
    if (!canonical && batch.statuses.size() > 1) {
        auto entries = std::move(document_.obligations);
        auto statuses = std::move(batch.statuses);
        document_.obligations.clear();
        batch.statuses.clear();
        for (std::size_t i = 0; i < entries.size(); ++i) {
            document_.obligations.push_back(std::move(entries[i]));
            batch.statuses.push_back(std::move(statuses[i]));
            write_batch(batch);
        }
        return;
    }
    const auto base = directory_ / ((&batch == &native_ ? "batch-" : "composition-") + std::to_string(batch.count++));
    std::string expected;
    for (std::size_t i = 0; i < batch.statuses.size(); ++i)
        expected += artifact::replay_report_line(batch.statuses[i], i, document_.obligations[i]);
    expected += "COMPLETE " + std::to_string(batch.statuses.size()) + "\n";
    if (canonical)
        write(base.string() + ".evidence", text);
    else
        write(base.string() + ".wire", replay::document(document_));
    write(base.string() + ".expected", expected);
    document_.obligations.clear();
    batch.statuses.clear();
}

void ReplayCapture::append_composition_inputs() {
    if (verification_context_ != input_context_)
        inputs_ << "C " << verification_context_ << '\n';
    if (!composed_inputs_.is_open()) {
        inputs_ << pending_inputs_;
        return;
    }
    composed_inputs_.close();
    if (!composed_inputs_)
        throw std::runtime_error("M5 capture cannot close composition inputs");
    const auto path = directory_ / "composition-inputs";
    std::ifstream source(path, std::ios::binary);
    std::array<char, 16384> block{};
    while (source.read(block.data(), block.size()) || source.gcount() != 0)
        inputs_.write(block.data(), source.gcount());
    if (!source.eof() || source.bad() || !inputs_)
        throw std::runtime_error("M5 capture cannot append composition inputs");
    source.close();
    fs::remove(path);
}

// The ledger orders native, written, then auxiliary checks. Composition
// runs during native verification. Keep its checks in their original order.
void ReplayCapture::finish_composition() {
    if (composed_checks_ == 0)
        return;
    append_composition_inputs();
    for (std::size_t i = 0; i < composed_.count; ++i) {
        const auto from = directory_ / ("composition-" + std::to_string(i));
        const auto to = directory_ / ("batch-" + std::to_string(native_.count++));
        const auto extension = fs::exists(from.string() + ".wire") ? ".wire" : ".evidence";
        fs::rename(from.string() + extension, to.string() + extension);
        fs::rename(from.string() + ".expected", to.string() + ".expected");
    }
    observations_ += composed_observations_;
    observation_index_ += composed_checks_;
    auxiliary_checks_ += composed_checks_;
}

void ReplayCapture::finish() {
    if (directory_.empty())
        return;
    if (observed_ != program_.obligations.size() || candidates_ + trusted_ + skipped_ != observed_)
        throw std::runtime_error("M5 capture did not account for every obligation");
    flush(native_);
    flush(composed_);
    document_.definitions.clear();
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
        flush(native_);
    }
    // Capture induction arms, composed callee contracts and imported Law
    // admissions, including judgments refused before final verification.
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
        flush(native_);
    }
    // Composition follows generation in the auxiliary ledger. Each batch
    // uses the same snapshot that accompanied the final obligations.
    finish_composition();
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
                                       std::to_string(native_.count) + "\n");
}
} // namespace cppl::automation::detail
