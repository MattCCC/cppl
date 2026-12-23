#pragma once

// The laws a unit's verification interface records for the units that state
// them too (SPEC.md TU-004, LAW-007). What a unit makes of those it imports is
// decided where its own laws are given evidence (Program::recorded_laws).

#include "cppl/artifact/interface.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::obligations {

// The laws of `program` another unit may take the proof of: each the kernel
// accepted, whether an author or the search proved it, with the evidence
// accepted (`accepted`, one per result) and every trusted law that evidence
// supposes. A law whose sides are equal by definition is left out, since every
// unit closes it at once, and so is one past what an interface may record: the
// laws that stand in `unit`, its source file, come before those of the headers,
// and a mathematical law comes with every claim that its proof names (SPEC.md
// SCHEMA-100). A law left out is proven anew by the unit that states it, or
// refused there.
[[nodiscard]] std::vector<artifact::LawRecord> exported_laws(
    const Program& program, const std::vector<ObligationResult>& results,
    const std::vector<std::optional<kernel::ProofTerm>>& accepted, std::string_view unit);

// SPEC: SCHEMA-100
// What a report says of a law this unit does not prove, where an imported
// interface holds the claim of a mathematical law of that name, and this unit
// states the law in a form that takes no such claim. Otherwise empty.
[[nodiscard]] std::string untaken_claim(const Imports& imports, std::string_view name);

} // namespace cppl::obligations
