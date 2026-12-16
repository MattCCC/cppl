#pragma once

// Laws proven in one translation unit and stated in another (SPEC.md TU-004,
// LAW-007): what a unit's verification interface records of its own, and what
// the interfaces it imports offer for the laws it states.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/interface.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/law_source.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <map>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// The laws of `program` another unit may take the proof of: each the kernel
// accepted with no trusted premise, whether an author or the search proved it,
// with the evidence accepted (`accepted`, one per result). A law whose sides
// are equal by definition is left out, since every unit closes it at once, and
// so is one past what an interface may record. A law left out is proven anew by
// the unit that states it, or refused there.
[[nodiscard]] std::vector<artifact::LawRecord> exported_laws(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const std::vector<std::optional<kernel::ProofTerm>>& accepted);

// The laws the imported interfaces record, offered to the laws of one unit. A
// record is offered only where this unit's law, the definitions it depends on
// and the compiler are the ones it was written for, byte for byte
// (artifact::read_portable); its name is shown and never matched.
class ImportedLaws final : public automation::LawSource {
  public:
    explicit ImportedLaws(const std::vector<obligations::ImportedLaw>& laws);

    [[nodiscard]] bool empty() const {
        return laws_.empty();
    }

    [[nodiscard]] std::vector<automation::Evidence> candidates(const kernel::Context& context,
                                                               const kernel::Proposition& goal) const override;

  private:
    // By the identity of the statement, in the order the interfaces are named.
    std::multimap<std::string, obligations::ImportedLaw> laws_;
};

} // namespace cppl::driver::detail
