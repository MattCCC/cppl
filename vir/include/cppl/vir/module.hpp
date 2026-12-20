#pragma once

#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace cppl::vir {

struct Parameter {
    std::string name;
    Type type;
    source::ParameterPassing passing = source::ParameterPassing::Value;

    friend bool operator==(const Parameter&, const Parameter&) = default;
};

// Whether the formal layer may treat this function as a mathematical function.
//
// Pure is recorded only after the purity rules have been checked against the
// resolved body; it is never taken on the strength of the `pure` word alone
// (SPEC.md 13.3).
enum class Purity : std::uint8_t {
    Unknown,
    Pure,
};

// The contract a verified function must satisfy (GRAMMAR.md 6).
//
// `postcondition` is stated over the function's parameters and one more, in
// last position, standing for the value the function returns. That parameter is
// what `result` denotes; it exists only in the specification. The
// preconditions, in source order, conjoin (SPEC.md 11.5).
// `capabilities` are the memory propositions an `expects` clause states
// (SPEC.md 12.10). They are kept beside the preconditions rather than among
// them because they are not kernel propositions: the obligation layer supposes
// them as context hypotheses and the kernel never sees them (RFC 0014 §10).
// Putting them in `preconditions` would conjoin them into the goal, which is
// exactly the rejected option.
struct Contract {
    std::vector<Expr> preconditions;
    std::vector<Capability> capabilities;
    Expr postcondition;
    source::SourceRange range;

    // The components of a `decreases` measure over the parameters, in order,
    // when the function asks that it terminate (SPEC.md TERMINATION-004). Every
    // recursive call owes a strictly smaller tuple, and the contract is then a
    // total-correctness claim.
    std::vector<Expr> measures;
    source::SourceRange measure_range;
};

struct MemoryUse {
    Capability requested;
    std::vector<std::uint32_t> arguments;
};

struct Function {
    FunctionId id;
    SymbolId symbol;
    std::string qualified_name;
    std::vector<Parameter> parameters;
    Type result;
    Purity purity = Purity::Unknown;
    std::optional<Contract> contract;

    // The contract each later `verified` declaration of the same function
    // states, as a header declaration and the definition both may. One function
    // has one contract, so each must state exactly `contract`; the obligation
    // layer compares them by meaning and refuses a conflict (SPEC.md TU-003).
    std::vector<Contract> redeclared_contracts;

    // The returned expression or conditional return tree. Absent when the body shape
    // is outside the modeled fragment; such a function cannot be admitted as a
    // formal definition.
    std::optional<Expr> returned_value;

    // What the formal core unfolds for a pure function where that is not
    // `returned_value` itself: the value a member function with an implicit
    // object returns, read from its leaf parameters, once its body is seen to
    // hand every leaf back as it was given (SPEC.md PURE-001, CLASS-008).
    // `returned_value` still states the post-state its contract is verified
    // against. Unset where `returned_value` is the definition.
    std::optional<Expr> definition;

    // A virtual member function's dispatch (SPEC.md CONTRACT-014, CLASS-016):
    // the functions it directly overrides, each owed a check that this one is
    // substitutable for it, and whether it is abstract -- pure virtual with no
    // body in this unit, whose contract holds of a call through it only
    // because every override is checked against it -- and how many of
    // `parameters`, first, are its implicit object's leaves. Absent for a
    // function that is not virtual.
    struct Dispatch {
        bool abstract = false;
        std::vector<SymbolId> overridden;
        std::size_t receiver = 0;
        // The Clang-resolved, injective embedding of each base receiver's
        // leaves into this receiver. Never inferred from names or types.
        std::vector<std::optional<std::vector<std::size_t>>> receiver_maps = {};

        friend bool operator==(const Dispatch&, const Dispatch&) = default;
    };
    std::optional<Dispatch> dispatch;

    // A constructor (SPEC.md CONTRACT-011, CLASS-004): how many of
    // `parameters`, first, are the leaves of the object it constructs. They
    // hold no value at entry, so their refinements are neither supposed by its
    // body nor owed by its callers there; each is owed at its normal return.
    std::optional<std::size_t> constructed;

    // Each member of the implicit object whose type states a refinement of
    // the whole, as an `Aggregate` of `ParameterRef`s at that member's type.
    // Its membership is a precondition, except of a constructor, and a
    // postcondition, as a refined leaf parameter's is (SPEC.md REFINE-055,
    // REFINEOBL-007; TRUST.md TCB-AGGREGATE-006).
    std::vector<Expr> object_premises;

    // A verified function this unit declares and does not define. Its contract is
    // stated from the declaration, and it is established here only by a validated
    // verification interface of the unit that defines it (SPEC.md TUBOUND-003); it
    // never has a body to discharge it from.
    bool defined_elsewhere = false;

    // Whether the function is one entity across translation units (external
    // linkage), so another unit's verification interface may describe it and
    // this unit's may describe it to others (SPEC.md TUBOUND-004).
    bool external_linkage = false;

    // The native symbol Clang gives the function for the unit's target, empty
    // where it has no external linkage: the symbol a call from this unit is
    // linked to, so a record another unit binds to a different one is not the
    // function this unit calls (SPEC.md BIND-003).
    std::string linkage_name;

    // Clang's canonical signature identity at the interface boundary
    // (SPEC: TUBOUND-004). Independent of proof parameter lowering.
    std::optional<source::Digest> interface_type = std::nullopt;

    // The standard-library models its contract or body uses, each once, in
    // `RepresentationKind` order (SPEC.md STDMODEL-018, RFC 0020 §10). What a
    // model states is a trusted assumption, so every claim resting on this
    // function's contract names these in its trust closure.
    std::vector<source::RepresentationKind> library_models;
    // TRUSTED-010. Body evidence never enters the public contract.
    std::vector<MemoryUse> memory_uses = {};

    source::SourceRange range;
};

// A Law: a universally quantified proposition over its parameters.
//
// A Law with a precondition states an implication. The premise is not a claim
// the Law makes: it is what the conclusion is stated under (GRAMMAR.md 3).
struct Law {
    LawId id;
    std::string name;
    std::vector<Parameter> parameters;
    Expr proposition;
    std::optional<Expr> premise;
    source::SourceRange range;
    source::SourceRange proposition_range;
    source::SourceRange premise_range;

    // An explicit assumption (SPEC.md 27). Its proposition is still stated to
    // the formal core, so it must be expressible and it can be used like any
    // other law; what differs is that nothing discharges it, and its status is
    // TRUSTED rather than PROVEN.
    bool trusted = false;
    std::vector<Expr> dependent_parameters = {};
};

// A trusted law whose conclusion is a memory proposition (SPEC.md TRUSTED-003,
// VERIFIED-044): `trusted law name(params) proves (readable(p));`.
//
// A capability is not a proposition the kernel checks (RFC 0014 §10), so this
// is not a `Law`: it has no proposition to lower and no obligation, and keeping
// it off that list is what makes it impossible to lower a placeholder in its
// place. It is an explicit assumption with its own identity and location, and
// the trust report names it. A trusted law supplies what it states only to the
// statements that name it (TRUSTED-008), and no statement names evidence for a
// capability, so nothing rests on one.
struct MemoryAssumption {
    std::string name;
    std::vector<Parameter> parameters;
    std::optional<Expr> premise;
    std::vector<Capability> capabilities;
    source::SourceRange range;
    // Ordered memberships of indexed parameters. Index definedness is owed
    // before each membership and before the explicit premise is available.
    std::vector<Expr> dependent_parameters = {};
};

// The written proof steps of GRAMMAR.md 5, resolved.
//
// A step is a typed node naming the proof it uses, not a tactic name to be
// interpreted later. What each step means as evidence is decided when it is
// lowered to a kernel proof term; whether that evidence holds is decided by the
// kernel alone.

struct ReflexivityStep {
    friend bool operator==(const ReflexivityStep&, const ReflexivityStep&) = default;
};

// Evidence a step names: a proof declared in this unit, a premise this proof
// has assumed, or a law. Which of them it is is settled when the name is
// resolved, and is never re-decided from the spelling afterwards.
struct ProofRef {
    ProofId proof;

    friend bool operator==(const ProofRef&, const ProofRef&) = default;
};

struct HypothesisRef {
    std::uint32_t assumption = 0; // which `assume` in this body bound the name

    friend bool operator==(const HypothesisRef&, const HypothesisRef&) = default;
};

// A trusted law used as evidence (SPEC.md PROOFSRC-005, TRUSTED-002). There is
// no evidence for it to build: the proof naming it is established relative to
// it, so its proposition is a premise of what the kernel checks and the
// dependency cannot be lost on the way to the trust report.
struct TrustedLawRef {
    LawId law;

    friend bool operator==(const TrustedLawRef&, const TrustedLawRef&) = default;
};

// An ordinary law used as evidence (SPEC.md LAW-003, PROOFSRC-005). Stating it
// establishes nothing (LAW-002): what stands for it is the evidence the law has
// in this unit, and where it has none the step has none.
struct LawRef {
    LawId law;

    friend bool operator==(const LawRef&, const LawRef&) = default;
};

struct Reference {
    std::variant<ProofRef, HypothesisRef, TrustedLawRef, LawRef> node;
    std::string name;

    friend bool operator==(const Reference&, const Reference&) = default;
};

// `exact p;` - p's proposition must be the goal itself.
//
// `arguments` are the terms p is instantiated at before it is compared with the
// goal, one universal elimination each, in written order.
struct ExactStep {
    Reference evidence;
    std::vector<Expr> arguments;

    friend bool operator==(const ExactStep&, const ExactStep&) = default;
};

// `apply p;` - p's conclusion, instantiated at `arguments`, must be applicable
// to the goal. Each premise it carries becomes a goal of its own.
struct ApplyStep {
    Reference evidence;
    std::vector<Expr> arguments;

    friend bool operator==(const ApplyStep&, const ApplyStep&) = default;
};

// `assume h : P;` - names the premise of the goal being proven (GRAMMAR.md
// 5.4). It introduces nothing of its own: the proposition must be the premise
// the goal already supposes.
struct AssumeStep {
    std::string name;
    Expr proposition;

    friend bool operator==(const AssumeStep&, const AssumeStep&) = default;
};

// `rewrite p;` - p's equality, instantiated at `arguments`, transforms the
// goal, and what it leaves is a goal of its own (GRAMMAR.md 5.5).
struct RewriteStep {
    Reference evidence;
    std::vector<Expr> arguments;

    friend bool operator==(const RewriteStep&, const RewriteStep&) = default;
};

// `contradiction p;` - p's evidence, instantiated at `arguments`, together with
// the premises standing where it is written, cannot all hold; that closes the
// goal whatever its shape (GRAMMAR.md 5.6, SPEC.md CASE-011, CASE-013).
//
// This is a distinct step rather than an `apply` of a false premise because what
// it claims is distinct: that this context cannot occur. Written as an omitted
// case's discharge (`CaseArm::omitted`), that claim becomes an obligation of its
// own, recorded under its own origin so it is never reported as an unreachable
// runtime path (SPEC.md CASE-012, CASE-016).
struct ContradictionStep {
    Reference evidence;
    std::vector<Expr> arguments;

    friend bool operator==(const ContradictionStep&, const ContradictionStep&) = default;
};

struct CaseArm;

// `cases s { ... }` - proof-side reasoning over the states of an ordinary C++
// value (SPEC.md 20). It is not runtime control flow and generates no runtime
// code: every arm proves the enclosing goal under the facts its case supplies.
//
// Nothing here names a representation. The subject's decomposition provider
// says what the cases are; this records only which of them each arm claims to
// prove, so the obligation layer can ask the provider again and check that the
// arms cover the partition it describes.
struct CasesStep {
    Expr subject;
    std::vector<CaseArm> arms;
};

struct ProofStep;
struct ProductStep {
    Expr subject;
    std::vector<ProofStep> steps;
};

// `induction x { zero => { ... } successor(pred) => { ... } }`, or `induction x;`
// for automation in every case (SPEC.md 21, GRAMMAR.md 5.8).
//
// The subject is a parameter of the proof whose type is an unsigned machine
// integer, and what is recorded is where its quantifier stands, never its
// name: `level` is the parameter's position less the parameters enclosing zero
// arms have already consumed, which is the number of binders the goal leads
// with in front of the subject's. The obligation layer states the induction
// over exactly that quantifier and hands the kernel the rule's two premises,
// which the kernel derives again for itself (FOUNDATIONS.md 74).
//
// Inside an arm the subject is out of scope. Every expression an arm's steps
// hold has already been stated for the binders that stand there: in the zero
// arm the subject's quantifier is gone and the parameters after it moved in by
// one; in the successor arm the predecessor stands where the subject stood.
struct InductionStep {
    std::uint32_t level = 0;
    std::string subject;
    Type type;
    // `induction x;`: no arms were written, and each case is left to automation.
    bool automatic = false;
    std::vector<ProofStep> zero;
    std::vector<ProofStep> successor;
    source::SourceLocation zero_location;
    source::SourceLocation successor_location;
    // The name the successor arm gives the predecessor, for a description of
    // the proof's states only.
    std::string predecessor = {};
};

// `let h : P = e;` or `let h : P = { ... }` - establishes `P`, then names it
// for the steps that follow (RFC 0024). `P` is proved either by `evidence`,
// instantiated at `arguments` exactly as `exact` would use it, or by `body`,
// which closes `P` as a goal of its own. The steps after it prove the
// enclosing goal with `P` standing as a premise: an implication introduction
// under an implication elimination, so the kernel checks the evidence for `P`
// and its use alike.
struct LetStep {
    std::string name;
    Expr proposition;
    std::optional<Reference> evidence;
    std::vector<Expr> arguments;
    std::vector<ProofStep> body;
};

struct ProofStep {
    std::variant<ReflexivityStep, ExactStep, ApplyStep, AssumeStep, RewriteStep, ContradictionStep, CasesStep,
                 ProductStep, InductionStep, LetStep>
        node;
    source::SourceLocation location;
};

struct CaseArm {
    // Which case of the subject's decomposition this arm proves. Absent for the
    // residual case, which is the one the provider does not enumerate.
    std::optional<std::uint32_t> descriptor;

    // The label as the provider spells it, for diagnostics only.
    std::string label;

    // The case was omitted and discharged by contradiction (SPEC.md 20.2
    // CASE-004 clause 2) rather than proven by an arm body. `steps` holds the
    // single contradiction step, checked under this case's discriminator
    // premise; the branch's goal is then closed from that contradiction, never
    // from the goal being provable on its own.
    bool omitted = false;

    std::vector<ProofStep> steps;
    source::SourceLocation location;
};

// A written proof: evidence an author supplied for one Law.
struct Proof {
    ProofId id;
    std::string name;
    std::optional<LawId> law;
    std::vector<Parameter> parameters;
    Expr proposition; // the resolved `proves` clause
    std::vector<ProofStep> steps;
    source::SourceRange range;
    std::vector<Expr> dependent_parameters = {};
};

// A refinement type: an ordinary C++ base type and a predicate its values
// satisfy (SPEC.md 17).
//
// `predicate` is stated over the declaration's indices and one more parameter, in
// last position, standing for the value being refined. That parameter is what
// `self` denotes; it exists only in the specification. The type has no runtime
// representation of its own, so nothing here reaches code generation - what the
// program keeps is the base type (SPEC.md 17.8).
struct RefinementDeclaration {
    std::string name;
    Type base;
    std::vector<Parameter> indices;
    Expr predicate;
    source::SourceRange range;
    source::SourceRange predicate_range;
    std::string identity = {};
};

struct Module {
    std::vector<Function> functions;
    std::vector<Law> laws;
    std::vector<MemoryAssumption> memory_assumptions;
    std::vector<Proof> proofs;
    std::vector<RefinementDeclaration> refinements;

    [[nodiscard]] const Function* find(const SymbolId& symbol) const;

    // The declaration a refinement name stands for, or null when the name is not
    // one this unit declares.
    [[nodiscard]] const RefinementDeclaration* find_refinement(std::string_view name) const;
};

} // namespace cppl::vir
