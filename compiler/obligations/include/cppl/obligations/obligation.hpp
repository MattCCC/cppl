#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace cppl::obligations {

// A content-derived identity: the same obligation, produced by any run of the
// same compiler on the same input, has the same id (ARCHITECTURE.md 53).
struct ObligationId {
    source::Digest digest;

    [[nodiscard]] std::string text() const {
        return digest.to_short_hex(16);
    }

    friend bool operator==(const ObligationId&, const ObligationId&) = default;
};

enum class Origin : std::uint8_t {
    LawProposition,
    ProofProposition,
    FunctionContract,
    CallPrecondition,
    ReturnPath,
    LoopEntry,        // a loop invariant holds when the loop is entered
    LoopPreservation, // an iteration re-establishes a loop invariant
    LoopDescent,      // an iteration strictly decreases a loop measure (SPEC.md 24.3)
    // A call within a recursion group is made at a strictly smaller measure
    // than the caller was entered with (SPEC.md TERMINATION-005, TERMINATION-007).
    CallDescent,
    RefinementIntroduction, // a value enters a refinement type (SPEC.md 17.2)
    // A subscript's index is within its array's extent (SPEC.md 12.10
    // VERIFIED-038). This is a proposition about values, so the kernel proves
    // it; only the capability part of an access is tracked contextually.
    ElementBounds,
    // A case omitted from a `cases` statement cannot occur (SPEC.md 20.2
    // CASE-004). Distinct from ImpossiblePath even though the same checked
    // contradiction discharges both: they claim different things, and CASE-012
    // and CASE-016 forbid reporting one as the other.
    OmittedCase,
    // A runtime path is unreachable: `contradiction evidence;` written in a
    // verified body (SPEC.md 12.7 VERIFIED-023, VERIFIED-045).
    ImpossiblePath,
    // An operation a verified body evaluates has defined behavior where it is
    // evaluated: a signed result is representable, a divisor is not zero, a
    // signed division is not the least value over -1, a value converted to a
    // signed type fits it (SPEC.md ARITH-009, DEFINEDBEHAVIOR-001 to
    // DEFINEDBEHAVIOR-003).
    DefinedBehavior,
    // An override's precondition follows from that of the function it
    // overrides, and under that precondition its postcondition implies the
    // overridden function's (SPEC.md CONTRACT-014, CLASS-006): what makes a
    // call through the overridden function sound for whatever override it runs.
    OverridePrecondition,
    OverridePostcondition
};

std::string describe(Origin origin);

// The identity of a claim that a context cannot occur: an omitted case, or an
// unreachable runtime path (SPEC.md CASE-016). The origin is part of it, so the
// two never share an identity even when they state the same proposition and are
// discharged by the same evidence. `position` separates two claims with the
// same subject and goal by the order they were written in, which, unlike a line
// number, survives unrelated edits.
[[nodiscard]] ObligationId identify_impossibility(Origin origin, const kernel::Context& context,
                                                  const std::string& subject, const kernel::Proposition& goal,
                                                  std::uint64_t position);

// A trusted law that evidence rests on (SPEC.md TRUSTED-002, FOUNDATIONS.md
// 130). Evidence established relative to trusted laws is checked by the kernel
// with each of their propositions supposed as a premise, so the list it carries
// is exactly what it may use without proof, and nothing it uses can be missing
// from it.
struct TrustedPremise {
    vir::LawId law;
    std::string name;
    // The trusted law's own obligation, whose identity is derived from its
    // proposition rather than its spelling (TRUST.md TCB-TRUST-005).
    ObligationId identity;
    source::SourceLocation location;
    kernel::Proposition proposition;
    // Whether the evidence names the law itself, rather than using a proof
    // that does. Reporting only: the kernel sees the same premise either way.
    bool direct = false;
};

// What evidence established relative to `premises` proves: `goal`, supposed
// under each premise in turn, the first outermost. With no premises it is the
// goal itself.
[[nodiscard]] kernel::Proposition relative_to(const std::vector<TrustedPremise>& premises, kernel::Proposition goal);

// A written proof or an ordinary law whose evidence a claim's own evidence
// names: a proof statement's `exact`, `apply`, `rewrite` or `contradiction`, or
// the `contradiction` an omitted case or a runtime path claimed not to occur is
// closed by (TRUST.md Annex C.2, proof dependencies). Trusted laws are
// premises, kept apart.
struct ProofUse {
    std::string name;
    source::SourceLocation location;
    // Whether the name is an ordinary law's, whatever evidence the law has.
    bool law = false;
};

struct Obligation {
    ObligationId id;
    Origin origin = Origin::LawProposition;

    // What the obligation is about: a Law's name, or a verified function's
    // qualified name.
    std::string subject;

    // The Law this obligation states, where it states one. A contract states
    // no Law, so no written proof can name it: it is discharged from the
    // function's own body or not at all.
    std::optional<vir::LawId> law;
    std::optional<vir::ProofId> proof;

    // An explicit assumption the author wrote `trusted` for (SPEC.md 27).
    // Nothing discharges it: it is reported as TRUSTED, never as proven, and
    // the trust report names it.
    bool trusted = false;
    // LAW-007 also covers a typed declaration depending on a local Law.
    bool local_schema = false;

    kernel::Proposition goal;
    source::SourceRange range;

    // Evidence built from what the author wrote, for a claim that stands as an
    // obligation of its own: an omitted case, or a runtime path claimed not to
    // occur. It is submitted to the kernel against `goal` like any other
    // evidence and believed no more than any other.
    std::optional<kernel::ProofTerm> evidence;

    // The trusted laws that evidence rests on: it proves
    // `relative_to(assumptions, goal)`, which is what the kernel is given.
    std::vector<TrustedPremise> assumptions;

    // The written proofs that evidence names, each once, in the order met.
    std::vector<ProofUse> uses = {};

    // Why the evidence written for such a claim could not be built. The reason
    // was reported where it was found, so the claim stands unproven and is
    // never offered to a strategy that might establish it some other way
    // (SPEC.md CASE-005, CASE-015).
    std::optional<std::string> refusal;

    // What the goal compares, in the terms the author wrote, for a diagnostic
    // when it is not proven: a descent names the measure before and after.
    std::vector<std::string> explanation;

    // The source names of the goal's outermost quantifiers, outermost first,
    // as far as the obligation knows them: a law's or a proof's parameters, a
    // verified function's, then what its path binds, such as a call's result or
    // a loop's state. For a diagnostic only, such as a counterexample naming
    // the values it gives them; never part of the obligation's identity and
    // never read by anything that decides it.
    std::vector<std::string> binder_names = {};
    // Why nothing stated before unsafe code ran holds of a value it may have
    // left, by the position of that value's quantifier among the same. For a
    // diagnostic only, as those names are.
    std::map<std::size_t, std::string> binder_causes = {};
    std::string schema{};
    std::string schema_origin{};

    // The written proof whose body omits the case, for an omitted case of one,
    // so a report shows it with the claim that proof is for. Absent for any
    // other obligation, a case omitted in a verified body included: that one is
    // its contract's. For reporting only.
    std::optional<vir::ProofId> written_in = std::nullopt;
};

// A claim that a runtime path cannot occur, `contradiction evidence;` written
// in a verified body (SPEC.md VERIFIED-023), awaiting the evidence it names.
//
// Its obligation is generated with the body's other conditions, as the path's
// facts closed over `False`. The evidence can be built only once the proof the
// claim names has been, so the claim is recorded here and discharged after the
// written proofs are lowered.
struct PathClaim {
    std::size_t obligation = 0; // into Program::obligations
    std::optional<vir::ProofId> proof;
    std::string evidence; // the name as written
    // The terms the proof is instantiated at, stated beneath every binder of
    // the obligation's goal, with their types.
    std::vector<kernel::Term> arguments;
    std::vector<kernel::Type> argument_types;
    source::SourceLocation location;
};

// Evidence an author wrote, lowered to a kernel proof term.
//
// Lowering decides what the written statement means as a proof term. It does
// not decide whether that term proves anything: the term goes to the kernel
// like any other (TRUST.md 5.1).
struct WrittenProof {
    vir::ProofId id;
    std::string name;
    std::optional<vir::LawId> law;

    // The proposition the `proves` clause claims: the law named there,
    // instantiated at the arguments it was named with, closed over the proof's
    // own parameters. It is the law's own proposition exactly when the proof
    // discharges the law rather than one instance of it.
    kernel::Proposition goal;
    bool closes_law = false;

    // The trusted laws the proof rests on, its own and those of every proof it
    // uses, ordered by declaration. `term` proves `relative_to(assumptions,
    // goal)`: a proof that names no trusted law, directly or through another
    // proof, has none and proves `goal` itself.
    std::vector<TrustedPremise> assumptions;

    // The written proofs its statements name as evidence, each once, in the
    // order met. What those use in turn is theirs to list.
    std::vector<ProofUse> uses = {};

    kernel::ProofTerm term;
    source::SourceRange range;
};

// The evidence another translation unit recorded for a law this unit states and
// writes no proof of (SPEC.md TU-004, LAW-007).
//
// Nothing of the other unit is relied on. This unit's kernel accepted `term` for
// the law as it is stated here, under the definitions this unit has, and checks
// it again where the law is verified. What the other unit's proof supposed is
// supposed here only as trusted laws this unit states itself, and `assumptions`
// names each, so no assumption crosses a unit unnamed (TRUSTED-002).
struct RecordedLaw {
    vir::LawId law;
    // Which interface recorded it, in words, for a report.
    std::string source;
    // Ordered by declaration. `term` proves `relative_to(assumptions, goal)`.
    std::vector<TrustedPremise> assumptions;
    kernel::ProofTerm term;
};

// Everything the kernel needs in order to decide the obligations of one
// translation unit: the definitions it may unfold, the goals themselves, and
// the evidence authors wrote for them.
// A refinement type's predicate, ready to be stated of a value (SPEC.md 17).
//
// `parameters` are the declaration's indices and then the value being refined,
// in that order, so the predicate is specialized at index values and the value
// exactly as a callee's precondition is specialized at a call's arguments.
struct RefinementPredicate {
    std::string name;
    std::vector<kernel::Type> parameters;
    kernel::Proposition predicate;
    std::string identity = {};
    // The predicate as the declaration states it, for a report naming what a
    // runtime validation tested (SPEC.md RUNTIMECHECK-014). Never read back.
    std::string statement = {};
    // Why a validation expression cannot test a value against this refinement
    // at run time, or nothing when it can: its predicate must have defined
    // behavior on every value of the base type (SPEC.md RUNTIMECHECK-020).
    std::optional<std::string> unvalidatable = std::nullopt;
    // Index membership is required at family application, independently of
    // whether its value predicate describes an empty range.
    std::optional<kernel::Proposition> index_requirements = std::nullopt;
    // The full verification carrier (including nested mathematical domains)
    // is needed by dependent formal equality. The kernel type alone erases
    // the observation policy and cannot reconstruct it.
    std::optional<vir::Type> verification_carrier = std::nullopt;
};

// A trusted law whose conclusion is a memory proposition (SPEC.md TRUSTED-003).
//
// It is an explicit assumption like any trusted law, TRUSTED and never proven,
// but it states no proposition the kernel checks, so it is carried here rather
// than as an obligation. An explicit entry request records its identity
// separately from logical premises (TRUSTED-010).
struct TrustedMemoryAssumption {
    std::string name;
    ObligationId identity;
    source::SourceLocation location;
    // What it admits, as written in the report: `readable(p, n)`.
    std::string statement;
    bool used = false;
};

// A verified pure function whose callers owe something of its arguments: a
// definition the formal core unfolds only where that holds (SPEC.md PURE-008).
// A specification that applies it owes `precondition` at its arguments, as a
// definedness condition of the application, and nothing supposes it there.
struct GuardedDefinition {
    std::string function; // USR
    std::string name;
    kernel::DefId definition;
    std::vector<kernel::Type> parameters;
    // Every precondition the contract states, and the membership of each
    // refined parameter, conjoined over `parameters` as binders.
    kernel::Proposition precondition;
    // The preconditions as written, for a report.
    std::string statement;
    // Set for a characterized function (SPEC.md SPECEXPR-006): `definition`
    // names nothing, and only the precondition is used, owed where an
    // application is evaluated. Nothing applies it as a definition.
    bool characterized = false;
};

// A verified pure function whose body is not a definition the formal core
// unfolds, which a contract clause may apply as the value its checked contract
// characterizes (SPEC.md SPECEXPR-006).
struct Characterization {
    std::string function;     // USR
    std::size_t contract = 0; // index into Program::contracts
};

// What an application of a Law inside a proposition denotes: the Law's own
// proposition, closed over its parameters (SPEC.md LAW-003, PROOF-009). It is
// a statement and never evidence that the Law holds.
struct LawStatement {
    vir::LawId law;
    std::string symbol; // USR
    std::string name;
    std::size_t parameters = 0;
    // Nothing until the Law has been stated to the formal core, so a Law's
    // own proposition cannot apply it.
    std::optional<kernel::Proposition> statement;
    // What stating it requires to be defined, closed over the same parameters.
    std::optional<kernel::Proposition> required;
};

struct Program {
    kernel::Context context;
    std::vector<Obligation> obligations;
    // How a diagnostic writes a part of a value of each type the unit names.
    Observations observations;
    // Why nothing stated earlier of a place holds of its value at a version
    // unsafe code may have left it at, by the function's symbol and that
    // version. For a diagnostic only (`Obligation::binder_causes`).
    std::map<std::string, std::unordered_map<std::uint32_t, std::string>> unknown_causes = {};
    // Admitted definitions only an application owing their preconditions may
    // unfold. None is in the map of total definitions, so a lowering not told
    // of these refuses an application rather than owing nothing for it.
    std::vector<GuardedDefinition> guarded;
    [[nodiscard]] const GuardedDefinition* guarded_definition(std::string_view function) const;

    // Every Law of the unit that was given formal meaning.
    std::vector<LawStatement> law_statements;
    [[nodiscard]] const LawStatement* law_statement(std::string_view symbol) const;

    // The verified pure functions whose bodies the formal core does not unfold
    // only because each is not one return expression, by USR: the candidates
    // for characterization (SPEC.md SPECEXPR-006).
    std::set<std::string> shaped;
    // Those characterized, in the order their contracts were established, and
    // the precondition an application of each owes, for those stating one.
    std::vector<Characterization> characterized;
    std::vector<GuardedDefinition> characterized_preconditions;
    // Why each other candidate is not characterized, by USR.
    std::map<std::string, std::string> uncharacterized;
    [[nodiscard]] const Characterization* characterization(std::string_view function) const;

    std::vector<TrustedMemoryAssumption> memory_assumptions;
    // Resolved declarations available to the body checker, in report order.
    std::vector<vir::MemoryAssumption> memory_rules = {};
    std::vector<WrittenProof> proofs;
    // At most one for a law, and none for one a written proof is for.
    std::vector<RecordedLaw> recorded_laws = {};
    [[nodiscard]] const RecordedLaw* recorded_law(const Obligation& obligation) const;
    std::vector<ContractVerification> contracts;
    std::vector<RefinementPredicate> refinements;

    // The library summaries the unit's verified bodies call, each once
    // (RFC 0020 §6). Kept apart from `contracts`: a summary is assumed, never
    // proven, and nothing may report one as a proven contract.
    std::vector<LibrarySummary> library;

    // The summary a library call names, or null when none was stated for it.
    [[nodiscard]] const LibrarySummary* library_summary(std::string_view symbol) const;

    // Claims that a runtime path cannot occur whose evidence is built once the
    // written proofs have been lowered. Empty after generation completes.
    std::vector<PathClaim> path_claims;

    // The predicate a refinement name states, or null when nothing declares it.
    [[nodiscard]] const RefinementPredicate* refinement(std::string_view name) const;

    // Laws whose written proof was refused. Their obligation stays open: the
    // author said how the law is established, and that evidence did not hold.
    std::vector<vir::LawId> refused_proofs;

    // Reserved fields of the typed compilation snapshot. Observations are
    // now sealed at the original check and never queued on a shared Program.
    struct ObservedWrittenCheck {
        std::vector<kernel::Definition> definitions;
        WrittenProof proof;
        bool accepted;
    };
    std::vector<ObservedWrittenCheck> replay_written_checks = {};

    struct ObservedAuxiliaryCheck {
        std::vector<kernel::Definition> definitions;
        std::string origin;
        kernel::Proposition goal;
        kernel::ProofTerm proof;
        source::SourceLocation location;
        bool accepted;
    };
    std::vector<ObservedAuxiliaryCheck> replay_auxiliary_checks = {};

    [[nodiscard]] const WrittenProof* proof_for(vir::LawId law) const;
    [[nodiscard]] bool proof_refused(vir::LawId law) const;

    // The same, for an obligation that may state no Law at all.
    [[nodiscard]] const WrittenProof* proof_for(const Obligation& obligation) const;
    [[nodiscard]] bool proof_refused(const Obligation& obligation) const;

    // Whether a proof written at `written` for `law` is the body of that Law:
    // the two are one declaration, so the body stands where the Law is stated.
    [[nodiscard]] bool law_body(const std::optional<vir::LawId>& law, const source::SourceLocation& written) const;
};

// Written refl introduces binders but never uses the hypotheses it introduces.
//
// A disjunctive goal has two shapes of evidence and nothing here decides which
// side holds, so `prefer_right` selects the one this candidate introduces. The
// caller offers both and the kernel decides; neither is believed.
[[nodiscard]] kernel::ProofTerm definitional_evidence(const kernel::Proposition& goal, bool prefer_right = false);

[[nodiscard]] kernel::ProofTerm automatic_evidence(const kernel::Context& context, const kernel::Proposition& goal,
                                                   bool prefer_right = false);

[[nodiscard]] std::optional<kernel::Proposition> rewrite_context(const kernel::Proposition& goal,
                                                                 const kernel::Term& target);

} // namespace cppl::obligations
