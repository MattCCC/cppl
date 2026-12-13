#pragma once

// M6 claim inventory. A separate, ordered record of the claims the verifier
// was asked to discharge. Reuse the canonical writer for semantic fields;
// neither the inventory nor its digest establishes a proposition.
#include "cppl/artifact/evidence.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <string>
#include <utility>

namespace cppl::artifact {

class ReplayInventory {
  public:
    explicit ReplayInventory(const EvidenceDocument& context) {
        EvidenceDocument header;
        header.kernel = context.kernel;
        header.core = context.core;
        header.definitions = context.definitions;
        text_ = "CPPL-OBLIGATION-INVENTORY 1\ncontext " + source::hash_bytes(write_evidence(header)).to_hex() + "\n";
        entry_.kernel = context.kernel;
        entry_.core = context.core;
    }

    void append(EvidenceObligation claim, bool trusted) {
        // The producer of the inventory does not need the proof. Hash every
        // other canonical field, including the goal, identity, source location
        // and the ordered premise names AND propositions. A strategy is not a
        // claim; different evidence for the same claim is allowed.
        claim.proof.reset();
        claim.strategy.clear();
        const char* status = trusted ? "TRUSTED" : claim.premises.empty() ? "PROVEN" : "RELATIVE";
        entry_.obligations.clear();
        entry_.obligations.push_back(std::move(claim));
        text_ += std::string(status) + " " + source::hash_bytes(write_evidence(entry_)).to_hex() + "\n";
        ++count_;
    }

    [[nodiscard]] std::string text() const {
        return text_ + "COMPLETE " + std::to_string(count_) + "\n";
    }

  private:
    EvidenceDocument entry_;
    std::string text_;
    std::size_t count_ = 0;
};

inline std::string replay_inventory(const EvidenceDocument& document) {
    ReplayInventory inventory(document);
    for (const auto& entry : document.obligations)
        inventory.append(entry, !entry.proof.has_value());
    return inventory.text();
}

} // namespace cppl::artifact
