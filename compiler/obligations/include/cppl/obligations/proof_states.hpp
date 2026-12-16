#pragma once

// What a written proof has left to prove before each of its statements, for
// `cppl explain` and an editor to show beside it. A description taken while the
// proof's evidence is built: nothing reads it back, it decides nothing, and a
// statement that offers evidence has not proven anything until the kernel
// accepts that evidence (TRUST.md 5.1).

#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::obligations {

// What became of one goal of a proof.
enum class GoalOutcome : std::uint8_t {
    Offered, // the statement, and those closing what it leaves, gave evidence
    Refused, // the statement itself was refused, and a diagnostic says why
    Open     // no statement is written for it, or a goal it leaves has none
};

// A value the goal may speak of.
struct ProofVariable {
    std::string name;
    std::string type;
};

// A fact standing where the statement is written. Its name is the one `assume`
// or `let` gave it, and empty where no statement has named it.
struct ProofPremise {
    std::string name;
    std::string proposition;
};

// One goal, and the statement written for it. What the proof has left after a
// statement is the goals that name its state as their parent: none, when the
// statement closes its goal.
struct ProofState {
    std::optional<std::size_t> parent; // into ProofTrace::states
    // Which of several goals of its parent it is, such as `case 'zero'`. Empty
    // for the goal the proof goes on with.
    std::string branch;
    std::string statement; // as C++L, abbreviated; empty when none is written
    source::SourceLocation location;
    std::vector<ProofVariable> variables;
    std::vector<ProofPremise> premises;
    std::vector<std::string> assumptions; // what the goal itself still supposes
    std::string goal;
    GoalOutcome outcome = GoalOutcome::Open;
};

// The states of one written proof, in the order its statements are written.
struct ProofTrace {
    std::string name;
    vir::ProofId proof;
    std::optional<vir::LawId> law;
    source::SourceLocation location;
    // Whether its evidence is the evidence of an obligation, whose verdict then
    // says what became of it. A proof of one instance of a law has none.
    bool discharges = false;
    // Whether the kernel accepted its evidence. Set by generation only for a
    // proof it had the kernel check; for one that discharges an obligation,
    // whoever reports it must ask that obligation's verdict.
    bool accepted = false;
    // Set when the proof has more states than are kept.
    bool truncated = false;
    std::vector<ProofState> states;
};

// The states kept of one proof.
inline constexpr std::size_t kMaxProofStates = 2000;

} // namespace cppl::obligations
