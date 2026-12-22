#pragma once

// What stands for an ordinary law in this unit (SPEC.md LAW-002, LAW-003,
// TU-004): the written proof that closes it, the evidence automation finds, or
// the evidence another unit recorded for it. Stating a law is none of these.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"

#include <cstdint>
#include <map>
#include <optional>
#include <string_view>
#include <vector>

namespace cppl::obligations::detail::generation {

// What the recorded evidence of a law says it is evidence of.
inline constexpr std::string_view kLawOrigin = "law";

// The identity of what a law states: its proposition and every definition that
// depends on, by name and content, whatever numbers a unit gave them. Nothing
// when one of those definitions is not in `context`.
[[nodiscard]] std::optional<source::Digest> stated_identity(const kernel::Context& context,
                                                            const kernel::Proposition& goal);

// Adds to `program.recorded_laws` each law no proof of `module` is written for,
// automation does not prove and an imported interface holds evidence of, where
// this unit's kernel accepts that evidence for the law as this unit states it.
//
// Evidence that supposes trusted laws is taken only where this unit states each
// of them, as the same proposition, as a trusted law of its own. One that is not
// leaves the law as it was, with the assumption named in what is reported of it.
void take_recorded_laws(const vir::Module& module, const Imports& imports, const CaseAutomation& automation,
                        Program& program);

// The evidence that stands for a law statements name.
struct EstablishedLaw {
    kernel::Proposition goal;
    std::vector<TrustedPremise> assumptions;
    kernel::ProofTerm term; // proves `relative_to(assumptions, goal)`
    ProofUse use;
};
using EstablishedLaws = std::map<vir::LawId, EstablishedLaw>;

enum class LawStanding : std::uint8_t {
    Established,
    // Another proof written for the law is still to be lowered.
    Awaited,
    Unproven,
};

// Where the evidence for the law `stated` states stands for the proof `by`, which
// names it, and `laws` with that evidence when it is established. `pending` are
// the proofs not lowered yet, `by` among them. A law its author wrote a proof for
// has the evidence that proof gives and no other.
[[nodiscard]] LawStanding establish_law(const Obligation& stated, const vir::Proof& by, const vir::Module& module,
                                        const std::vector<const vir::Proof*>& pending, const Program& program,
                                        const CaseAutomation& automation, EstablishedLaws& laws);

// The pending proof that `by` waits for before the evidence it names at `step`
// can be built: the proof that step names, or the proof written for the law it
// names. A proof that names its own law never closes it, so none waits for it.
[[nodiscard]] const vir::Proof* awaited_proof(const vir::Proof& by, const vir::Reference& step,
                                              const std::vector<const vir::Proof*>& pending);

// A statement of a proof body and the evidence it names.
struct NamedEvidence {
    const vir::ProofStep* step = nullptr;
    const vir::Reference* reference = nullptr;
};

// Every evidence `steps` name, those of the bodies and arms inside them
// included, in the order written.
[[nodiscard]] std::vector<NamedEvidence> evidence_named_in(const std::vector<vir::ProofStep>& steps);

// The `expects` clauses of `law` as its author wrote them, in source order. Its
// premise is their conjunction, and each join carries the provenance of the
// clause it adds (SPEC.md CONTRACT-024), so they are read back from the premise
// itself and each keeps the place it was written at. None where it has none.
[[nodiscard]] std::vector<const vir::Expr*> written_premises(const vir::Law& law);

} // namespace cppl::obligations::detail::generation
