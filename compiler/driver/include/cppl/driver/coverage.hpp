#pragma once

// Law coverage: which claims of a unit say something about each entry of its
// specification surface, read off the unit's VIR after the kernel decided
// (`cppl check --cppl-coverage`, docs/DEVELOPER_GUIDE.md, "Law coverage").
//
// It is a description, never evidence. Nothing in the compiler reads it back,
// so it cannot change what is verified, and a covered entry is not a proven
// property of the entry: that a proven claim names an enumerator says the claim
// is about it, not that the claim is strong (SPEC.md LAW-002, LAW-004).

#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver {

// A claim the unit makes: a law, a proof with a proposition of its own, a
// proof of one instance of a law, or a verified function's contract.
struct CoverageClaim {
    obligations::ClaimKind kind = obligations::ClaimKind::Law;
    std::string subject;
    source::SourceLocation location;
    // PROVEN only where the claim was proven, TRUSTED for a trusted law, and
    // absent for an abstract function's contract, which claims nothing
    // (SPEC.md CLASS-016).
    std::optional<obligations::Status> status;
};

enum class CoverageKind : std::uint8_t {
    // One logical case of a scoped enumeration: enumerators sharing a value
    // are one case, the first declared naming it and the rest its aliases.
    Enumerator,
    // A member of a record a claim or a verified function's signature uses.
    Field,
    // A function this unit verifies.
    Function,
};

// How a claim reaches an entry.
enum class CoverageLink : std::uint8_t {
    // The claim's text names the entry: an enumerator, a member read or a call.
    Named,
    // The claim's conclusion is stated for every value of one of its parameters
    // whose type is the entry's enumeration, so it holds in the entry's case
    // too. Nothing in the text names the entry.
    EveryValue,
    // The entry is the function the claim is the contract of.
    Contract,
    // A case analysis in the claim's proof or body has an arm for the entry's
    // state.
    Arm,
    // A case analysis omitted the entry's state and proved it cannot occur
    // (SPEC.md CASE-004).
    RuledOut,
};

struct CoverageUse {
    // Which claim, as an index into LawCoverage::claims.
    std::size_t claim = 0;
    CoverageLink link = CoverageLink::Named;
    // Where the claim reaches the entry: the name, the arm, or the claim itself
    // for EveryValue and Contract.
    source::SourceLocation at;
};

struct CoverageEntry {
    CoverageKind kind = CoverageKind::Enumerator;
    // The enumeration or record the entry belongs to; empty for a function.
    std::string owner;
    std::string name;
    // Other enumerators naming the same case.
    std::vector<std::string> aliases;
    // Where the entry is declared, when the unit records it: a field's and a
    // function's. Unknown (an empty file) for an enumerator.
    source::SourceLocation declaration;
    // A function with external linkage, which other units may call.
    bool exported = false;
    // The three are kept apart and none implies another:
    // - referenced: the text of a claim or of a proof names the entry, whatever
    //   became of the claim (syntactic);
    // - exercised: a case analysis in a proof or a verified body has an arm for
    //   the entry's state, or rules it out;
    // - constrained: a PROVEN claim's statement names the entry, holds for every
    //   value of its enumeration, or is the entry's own contract. A trusted or
    //   unresolved claim never constrains anything.
    std::vector<CoverageUse> referenced;
    std::vector<CoverageUse> exercised;
    std::vector<CoverageUse> constrained;
};

struct LawCoverage {
    std::vector<CoverageClaim> claims;
    // Enumerators and fields by the name of their owner, each owner's in the
    // order its type lists them, then functions in the unit's order.
    std::vector<CoverageEntry> entries;
};

[[nodiscard]] const char* describe(CoverageKind kind);
[[nodiscard]] const char* describe(CoverageLink link);

} // namespace cppl::driver
