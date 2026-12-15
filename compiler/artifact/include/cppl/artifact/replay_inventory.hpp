#pragma once

// M6 claim inventory. A separate, ordered record of the claims the verifier
// was asked to discharge. Keep the semantic fields, not just their hashes,
// so the independently extracted checker can compare them directly.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"

#include <expected>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::artifact {

inline constexpr std::string_view kReplayInventoryMagic = "CPPL-OBLIGATION-INVENTORY 2\n";

class ReplayInventory {
  public:
    explicit ReplayInventory(const EvidenceDocument& context) {
        claims_.kernel = context.kernel;
        claims_.core = context.core;
        claims_.definitions = context.definitions;
    }

    void append(EvidenceObligation claim, bool trusted) {
        // The private claim encoding uses the canonical evidence syntax to
        // avoid a second term/proposition reader. The fixed reflexivity term
        // is ONLY a marker for 'proof required', never proof evidence. The
        // enclosing magic prevents the sidecar from being read as evidence.
        claim.proof.reset();
        if (!trusted)
            claim.proof.emplace(kernel::ProofTerm::reflexivity());
        claim.strategy.clear();
        claims_.obligations.push_back(std::move(claim));
    }

    [[nodiscard]] std::string text() const {
        return std::string(kReplayInventoryMagic) + write_evidence(claims_);
    }

  private:
    EvidenceDocument claims_;
};

inline std::string replay_inventory(const EvidenceDocument& document) {
    ReplayInventory inventory(document);
    for (const auto& entry : document.obligations)
        inventory.append(entry, !entry.proof.has_value());
    return inventory.text();
}

// Read ONLY the inventory format. Re-encoding removes all non-marker proof
// terms and strategy text. The strict comparison rejects those fields rather
// than accidentally accepting arbitrary evidence as an expected inventory.
// A trusted claim cannot carry premises; all relative claims require proof.
inline std::expected<EvidenceDocument, std::string> read_replay_inventory(std::string_view text) {
    if (text.size() > kMaxEvidenceBytes || !text.starts_with(kReplayInventoryMagic))
        return std::unexpected("invalid replay inventory header or size");
    auto claims = read_evidence(text.substr(kReplayInventoryMagic.size()));
    if (!claims)
        return std::unexpected(claims.error());
    for (const auto& claim : claims->obligations) {
        if (!claim.proof && !claim.premises.empty())
            return std::unexpected("trusted inventory claim carries premises");
    }
    if (replay_inventory(*claims) != text)
        return std::unexpected("noncanonical replay inventory claim");
    return claims;
}

} // namespace cppl::artifact
