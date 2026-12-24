#pragma once

// The laws a unit's verification interface records for the units that state
// them too (SPEC.md TU-004, LAW-007). What a unit makes of those it imports is
// decided where its own laws are given evidence (Program::recorded_laws).

#include "cppl/artifact/interface.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::obligations {

// A proven law that an interface leaves out, since it has no room for it.
struct LeftOutLaw {
    std::string name;
    // Where it stands, which an interface does not say of the laws of a unit of
    // a library, and whether that is the source file of a unit and not a header.
    source::SourceLocation location{};
    bool own = false;
};

// SPEC: SCHEMA-100
struct ExportedLaws {
    std::vector<artifact::LawRecord> recorded;
    std::vector<LeftOutLaw> omitted;
    // The names of those among both that stand in the source file of the unit,
    // or of a unit of the library.
    std::vector<std::string> own{};
};

// The laws of `program` another unit may take the proof of: each the kernel
// accepted, whether an author or the search proved it, with the evidence
// accepted (`accepted`, one per result) and every trusted law that evidence
// supposes. A law whose sides are equal by definition is not among them, since
// every unit closes it at once. What an interface may record is bounded: the
// laws that stand in `unit`, its source file, come before those of the headers,
// and a mathematical law comes with every claim that its proof names (SPEC.md
// SCHEMA-100). A law left out is proven anew by the unit that states it, or
// refused there.
[[nodiscard]] ExportedLaws exported_laws(const Program& program, const std::vector<ObligationResult>& results,
                                         const std::vector<std::optional<kernel::ProofTerm>>& accepted,
                                         std::string_view unit);

// The laws that the interface of a library records of those which the
// interfaces of its units do, under the same bounds: first those that stand in
// the source files of the units, then those of their headers, each by name. One
// record of a statement that two units proved is enough, since whoever states
// it checks whichever is kept. It has the names that both give it. The order of
// `units` changes nothing. The laws left out are in the order of their names,
// also those that a unit has left out already and no other records.
[[nodiscard]] ExportedLaws joined_laws(const std::vector<const artifact::Interface*>& units);

// Gives `recorded` the laws, and the names of those left out.
void record_exported(artifact::Interface& recorded, ExportedLaws laws);

// SPEC: SCHEMA-100
// What a report says of a law this unit does not prove, where an imported
// interface has no room for a law of that name. Otherwise empty.
[[nodiscard]] std::string omitted_law(const Imports& imports, std::string_view name);

// SPEC: SCHEMA-100
// The same where an imported interface holds the claim of a mathematical law of
// that name, and this unit states the law in a form that takes no such claim,
// or where one leaves that law out. Otherwise empty.
[[nodiscard]] std::string untaken_claim(const Imports& imports, std::string_view name);

} // namespace cppl::obligations
