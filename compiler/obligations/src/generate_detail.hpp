#pragma once

// What the files that generate proof obligations share: the lowering of
// VIR into core terms, a proof body under construction, and the steps that
// build evidence for it.

#include "contradiction.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "law_evidence.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail::generation {

void explain_binders(const vir::Law& law, Obligation& obligation);

using detail::arithmetic_fact;

using detail::Failure;

using detail::Standing;

using detail::Unestablished;

using detail::DefinitionMap;

void lower_proofs(const vir::Module& module, const GenerationInputs& inputs, const DefinitionMap& definitions,
                  const Imports& imports, Program& program, diagnostics::Engine& engine,
                  const CaseAutomation& automation, std::vector<ProofTrace>* traces = nullptr);

// Defined in generate_terms.cpp.
std::unexpected<Failure> fail(std::string reason, const source::SourceLocation& location);

std::optional<kernel::Type> lower_type(const vir::Type& type);

// Lowers a VIR value expression into a core term.
//
// The core is total: every primitive it offers is defined on every input. A C++
// operator may be lowered onto one only when the C++ operator is equally total.
// Where it is not, the lowering refuses rather than pretending (SPEC.md 29, 31).
class TermLowering {
  public:
    TermLowering(const DefinitionMap& definitions, std::size_t parameter_count,
                 const detail::CallBindings* calls = nullptr, const detail::VersionBindings* versions = nullptr,
                 const detail::OpaqueBindings* opaque = nullptr)
        : definitions_(definitions),
          parameter_count_(parameter_count),
          calls_(calls),
          versions_(versions != nullptr ? *versions : detail::VersionBindings{}),
          opaque_(opaque) {}

    [[nodiscard]] std::expected<kernel::Term, Failure> lower(const vir::Expr& expr);

    // In a dependent collection, substituted arguments can be arbitrary
    // terms. Resolve their parameter leaves in the caller's telescope.
    using IndexReader = std::function<std::expected<kernel::Term, Failure>(const vir::Expr&)>;
    TermLowering& reading_indices(const IndexReader& reader) {
        indices_ = &reader;
        return *this;
    }

    // Lets the lowering apply the definitions `guarded` holds, which only a
    // lowering whose caller owes each application's precondition may
    // (SPEC.md PURE-008). Without it an application of one is refused.
    TermLowering& applying(const std::vector<GuardedDefinition>& guarded) {
        guarded_ = &guarded;
        return *this;
    }

    // Lets the lowering read a case-analysis payload as its projection, which
    // only a specification's lowering may: it owes the payload's state as a
    // definedness condition where it reads it (SPEC.md ARITH-010; TRUST.md
    // TCB-LIB-012). A body's read is a call its path binds, and a definition's
    // is refused.
    TermLowering& specifying(const std::vector<GuardedDefinition>& guarded) {
        payloads_ = true;
        return applying(guarded);
    }

  private:
    // Defined in float_terms.cpp.
    std::expected<kernel::Term, Failure> lower_floating(const vir::Expr& expr, const vir::Floating& floating);
    std::optional<std::expected<kernel::Term, Failure>> lower_classification(const vir::Expr& expr,
                                                                             const vir::Call& call);
    // What is stated of a floating value, as a term of the type `bool`.
    using FloatReader = std::function<std::expected<kernel::Term, Failure>(const kernel::Term&)>;
    std::expected<kernel::Term, Failure> with_floating(const vir::Expr& expr, const FloatReader& next);
    std::expected<kernel::Term, Failure> with_operands(const vir::Expr& expr, const vir::Floating& floating,
                                                       const std::vector<kernel::Term>& operands,
                                                       const FloatReader& next);
    static std::expected<kernel::Term, Failure> operation(const vir::Expr& expr, const vir::Floating& floating,
                                                          std::vector<kernel::Term> operands);

    const DefinitionMap& definitions_;
    const IndexReader* indices_ = nullptr;
    const std::vector<GuardedDefinition>* guarded_ = nullptr;
    bool payloads_ = false;
    std::size_t parameter_count_;
    const detail::CallBindings* calls_;
    detail::VersionBindings versions_;
    const detail::OpaqueBindings* opaque_;
    std::uint32_t replay_bound_ = std::numeric_limits<std::uint32_t>::max();
    std::size_t nodes_ = 0;
    // What the shift and bitwise operations of this value state, bounded by
    // `detail::kMaxBitTermNodes` (bits.hpp).
    std::uint64_t bit_nodes_ = 0;
};

// Defined in generate_propositions.cpp.
std::expected<kernel::Proposition, Failure> lower_proposition(const vir::Expr& expression, const Program& program,
                                                              const DefinitionMap& definitions,
                                                              std::size_t parameter_count);
// What a proposition states where every operation it evaluates is defined, and
// what that requires; stating it states both.
std::expected<kernel::Proposition, Failure> lower_truth(const vir::Expr& expression, const Program& program,
                                                        const DefinitionMap& definitions, std::size_t parameter_count);
std::expected<std::optional<kernel::Proposition>, Failure> lower_proposition_requirements(
    const vir::Expr& expression, const Program& program, const DefinitionMap& definitions, std::size_t parameter_count);
// Whether stating `expression` owes a definedness condition of its own.
bool owes_definedness(const Program& program, const DefinitionMap& definitions, const vir::Expr& expression,
                      std::size_t parameter_count);
std::expected<kernel::Proposition, Failure> range_dependent_parameters(
    const Program& program, const DefinitionMap& definitions, const std::vector<vir::Parameter>& parameters,
    const std::vector<vir::Expr>& memberships, kernel::Proposition body, bool reuse_existing = false);
// What applying `law` requires to be defined, closed over its parameters as
// its goal is, or nothing where every operation it evaluates always is.
std::expected<std::optional<kernel::Proposition>, Failure> law_requirements(const vir::Law& law, const Program& program,
                                                                            const DefinitionMap& definitions);
// What the premise of `law` owes to be well defined where it is written: each
// `expects` clause under the parameters' domains and the clauses before it,
// closed over the parameters; nothing where every operation always is
// (SPEC.md CONTRACT-024, SPECEXPR-007).
std::expected<std::optional<kernel::Proposition>, Failure> premise_requirements(const vir::Law& law,
                                                                                const Program& program,
                                                                                const DefinitionMap& definitions);

// The same for a contract clause that applies characterized functions (SPEC.md
// SPECEXPR-006): `calls` binds each application to its binder, which
// `parameter_count` counts, and each application owes the precondition
// `guarded` states of its function where it is evaluated.
std::expected<kernel::Proposition, Failure> lower_applying(const vir::Expr& expression, const Program& program,
                                                           const DefinitionMap& definitions,
                                                           std::size_t parameter_count, const CallBindings& calls,
                                                           const std::vector<GuardedDefinition>& guarded,
                                                           const IndexApplications& indices);

std::optional<kernel::Proposition> quantify_over(const Program& program, const std::vector<vir::Parameter>& parameters,
                                                 kernel::Proposition body, std::string& unrepresented,
                                                 const vir::Expr* conclusion = nullptr);

// Defined in generate_identity.cpp.
ObligationId identify(const kernel::Context& context, const std::string& law_name, const kernel::Proposition& goal);

inline void report(diagnostics::Engine& engine, diagnostics::Category category, const source::SourceLocation& location,
                   std::string message, std::string note = {}) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    diagnostic.location = location;
    if (!note.empty()) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), location});
    }
    engine.report(std::move(diagnostic));
}

// The same refusal with each of `notes` on a line of its own, so what a
// statement owes is said in the one diagnostic that refuses it.
inline void report(diagnostics::Engine& engine, diagnostics::Category category, const source::SourceLocation& location,
                   std::string message, std::vector<std::string> notes) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    diagnostic.location = location;
    for (std::string& note : notes) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), location});
    }
    engine.report(std::move(diagnostic));
}

// Defined in generate_evidence.cpp.
std::optional<kernel::Proposition> claimed_proposition(const vir::Proof& proof, const Obligation& obligation,
                                                       const Program& program, const DefinitionMap& definitions,
                                                       diagnostics::Engine& engine);

// The evidence a referenced proof supplies once it is instantiated.
//
// Each argument is one universal elimination. The proof term records the
// proposition it eliminates from so the kernel can check that step itself; the
// proposition tracked alongside is this layer's own account of where the
// elimination has got to, and the kernel derives it again independently.
struct Instantiation {
    kernel::Proposition proposition;
    kernel::ProofTerm term;

    // Whether an instantiation argument mentions a variable. Such evidence
    // means something only underneath the binders it was stated in, so it
    // cannot stand where those binders have not been introduced.
    bool open = false;
    // Definedness of the actual source arguments. An instantiation may be
    // consumed only after this condition is proven in the chosen scope.
    std::optional<kernel::Proposition> required = std::nullopt;
};

// Defined in generate_evidence.cpp.
// One argument eliminates a universal even behind implications. All
// preceding premises remain on the result in their original order.
const kernel::Forall* next_quantifier(const kernel::Proposition& proposition);
void specialize_evidence(kernel::Proposition& proposition, kernel::ProofTerm& evidence,
                         const kernel::Forall& quantified, const kernel::Term& argument);

std::optional<Instantiation> instantiate_evidence(const vir::Proof& proof, const vir::Reference& evidence,
                                                  Instantiation state, const std::vector<vir::Expr>& arguments,
                                                  std::size_t depth, const DefinitionMap& definitions,
                                                  const Program& program, diagnostics::Engine& engine);

const kernel::Proposition* under_quantifiers(const kernel::Proposition& goal, std::vector<kernel::Type>& binders);

std::optional<kernel::Proposition> make_rewrite_context(const kernel::Proposition& goal, const kernel::Term& target);

kernel::ProofTerm quantify(const std::vector<kernel::Type>& binders, kernel::ProofTerm term);

// Definitional conversion of a proposition (SPEC.md 15.6.2): `available` is
// `goal` once the terms their equalities compare are normalized, and evidence
// for the first becomes evidence for the second.
bool convertible(const kernel::Context& context, const kernel::Proposition& available, const kernel::Proposition& goal);

kernel::ProofTerm converted(const kernel::Proposition& available, const kernel::Proposition& goal,
                            kernel::ProofTerm evidence);

// With `partial`, the definedness an implication owes in front of itself counts
// as one step towards the goal too.
std::optional<std::size_t> premises_before_the_goal(const kernel::Context& context,
                                                    const kernel::Proposition& available,
                                                    const kernel::Proposition& goal, bool exact, std::string& reason,
                                                    bool partial = false);

// What describing a proof's states needs to know of where a body stands. With
// no trace nothing is described, and nothing in here is ever read by what
// builds evidence.
struct Watched {
    ProofTrace* trace = nullptr;
    // The state whose statement is being lowered, which the next state follows.
    std::optional<std::size_t> within = std::nullopt;
    // What to call the next state, when it is one of several its parent leaves.
    std::string branch = {};
    // The source names of `Body::binders`, outermost first, and of the binders
    // the goal still leads with behind them.
    std::vector<std::string> names = {};
    // The names `assume` and `let` gave premises, by the number that stands
    // beside each in `Body::assumptions`.
    std::map<std::uint32_t, std::string> premises = {};
};

// A proof body under lowering: the evidence already built for the proofs it
// names, the premises standing in scope, and how far through the statement
// sequence the lowering has got.
//
// Statements are read once, in written order. A statement that leaves a goal
// behind is followed by the statements that close it, so the sequence is walked
// exactly as it was written and is never searched.
struct Body {
    const vir::Proof& proof;
    const kernel::Context& context;
    // The unit's stated refinements, so a proposition written in the body
    // quantifies as the one it is compared with does.
    const Program& program;
    const DefinitionMap& definitions;
    const std::vector<WrittenProof>& built;
    const std::map<std::uint32_t, std::size_t>& built_index;
    std::vector<std::pair<std::uint32_t, kernel::Proposition>> assumptions;
    std::uint32_t assumed = 0;
    std::size_t cursor = 0;

    // How many binders enclose the goal being proved. A goal states a
    // proposition that may quantify over binders of its own, so this is not the
    // proof's parameter count: it is what every term written here is stated
    // underneath, and what keeps a name in a statement denoting the same
    // variable however deeply the goal nests (SPEC.md 8).
    std::size_t depth = 0;
    // Source parameters still present after induction. A quantifier in
    // a statement starts here, before lifting past anonymous goal binders.
    std::size_t source_parameters = proof.parameters.size();
    const std::vector<vir::ProofStep>* steps = &proof.steps;
    source::SourceLocation body_location = proof.range.begin;

    // The types of those binders, outermost first, so `depth` is always their
    // count. A claim made inside the proof but checked on its own, an omitted
    // case (SPEC.md CASE-016), is closed over them.
    std::vector<kernel::Type> binders = {};

    // The omitted cases this body has established, each an obligation of its
    // own. They are submitted with the proof only once the proof is admitted,
    // so a refused proof leaves none behind.
    std::vector<Obligation>* omissions = nullptr;

    // The trusted laws the whole proof rests on, supposed outside everything
    // else in it, the first outermost (SPEC.md TRUSTED-006). They are not
    // standing premises: `assume` cannot name one and `contradiction` does not
    // reason from one unless a statement names it as evidence (TRUSTED-008).
    const std::vector<TrustedPremise>* trusted = nullptr;

    // The evidence of every ordinary law the body names, gathered before it is
    // lowered as the trusted laws are (law_evidence.hpp).
    const EstablishedLaws* laws = nullptr;

    // Where `induction x;` asks for evidence for each of its cases (SPEC.md
    // INDUCT-005). Absent, the short form is refused rather than guessed.
    const CaseAutomation* automation = nullptr;

    // Every verification type with a membership the unit's laws and proofs
    // range over (`ranged_types`).
    const std::vector<vir::Type>* ranged = nullptr;

    // Whether what this body proves owes the definedness of an operation it
    // evaluates (`owes_definedness`).
    bool partial = false;

    // The premises an enclosing induction states of every value of its subject,
    // each with that subject's name. None stands in the arms.
    std::vector<std::pair<std::uint32_t, std::string>> restated = {};

    // The unit's declarations, where a diagnostic says where a Law's `expects`
    // clause was written (SPEC.md CONTRACT-024). Nothing that builds evidence
    // reads it.
    const vir::Module* module = nullptr;

    // What says whose premise the goal about to be proved is, where a statement
    // left it to statements that do not follow (`open_premise`). The report of
    // the goal left open takes it; nothing that builds evidence reads it.
    std::vector<std::string> owed = {};

    Watched watched = {};
};

// The premises standing in a body that no statement has named. A case or an
// induction supplies an unnamed one; a range is the membership a goal supposes
// of a variable it quantifies over. An `assume` names either.
inline constexpr std::uint32_t kUnnamed = std::numeric_limits<std::uint32_t>::max();
inline constexpr std::uint32_t kRange = kUnnamed - 1;
// The original premise under a named definitional conversion. It cannot
// be named again as an independent premise (PROOF-008).
inline constexpr std::uint32_t kConverted = kRange - 1;

// Introduces binders in front of everything a body stands under, for as long as
// this lives: its depth, its binder types, and every premise already standing,
// which the kernel sees shifted past the new binders (check.cpp). Every premise
// in `Body::assumptions` is therefore stated at `Body::depth`, which is what
// lets a statement use any of them - and what lets `contradiction` state all of
// them as facts - without knowing where each was assumed.
class Underneath {
  public:
    Underneath(Body& body, const std::vector<kernel::Type>& binders)
        : body_(body),
          depth_(body.depth),
          count_(body.binders.size()),
          assumptions_(body.assumptions) {
        const auto added = static_cast<std::uint32_t>(binders.size());
        body.depth += binders.size();
        body.binders.insert(body.binders.end(), binders.begin(), binders.end());
        for (auto& assumption : body.assumptions) {
            assumption.second = kernel::shift(assumption.second, added);
        }
    }
    // Only ever shrinks: erasing the binders it added cannot allocate, where
    // resize() has a growing path that can throw out of a destructor.
    ~Underneath() {
        body_.depth = depth_;
        body_.binders.erase(body_.binders.begin() + static_cast<std::ptrdiff_t>(count_), body_.binders.end());
        body_.assumptions = std::move(assumptions_);
    }
    Underneath(const Underneath&) = delete;
    Underneath& operator=(const Underneath&) = delete;
    Underneath(Underneath&&) = delete;
    Underneath& operator=(Underneath&&) = delete;

  private:
    Body& body_;
    std::size_t depth_;
    std::size_t count_;
    std::vector<std::pair<std::uint32_t, kernel::Proposition>> assumptions_;
};

std::optional<Instantiation> outer_equality(const Body& body, const vir::ProofStep& step,
                                            const vir::RewriteStep& named);

std::optional<kernel::ProofTerm> transport(Body& body, const vir::ProofStep& step, const vir::RewriteStep& named,
                                           const kernel::Proposition& goal, diagnostics::Engine& engine,
                                           std::optional<Instantiation> instantiated = std::nullopt);

std::optional<kernel::ProofTerm> prove(Body& body, const kernel::Proposition& goal, diagnostics::Engine& engine);

// Defined in generate_states.cpp. `enter_state` describes `goal` as the body's
// next statement finds it and makes it the state later ones follow, or returns
// nothing once a proof has as many as are kept; `leave_state` records whether
// evidence came of it and returns to the state it followed. Both need a trace.
std::optional<std::size_t> enter_state(Body& body, const kernel::Proposition& goal);
void leave_state(Body& body, std::optional<std::size_t> entered, std::optional<std::size_t> within, bool offered);
// The subject of an induction, the binder at `level`, gives its place to the
// predecessor in the successor arm and is gone in the zero arm.
void subject_becomes(Body& body, std::size_t level, const std::optional<std::string>& predecessor);

// What `statement` offers for `goal`, its state described where the body is
// watched.
template <typename Statement>
std::optional<kernel::ProofTerm> watching(Body& body, const kernel::Proposition& goal, const Statement& statement) {
    if (body.watched.trace == nullptr) {
        return statement();
    }
    const std::optional<std::size_t> within = body.watched.within;
    const std::optional<std::size_t> entered = enter_state(body, goal);
    std::optional<kernel::ProofTerm> term = statement();
    leave_state(body, entered, within, term.has_value());
    return term;
}

// A term a membership may be stated of, with its type.
struct Candidate {
    kernel::Type type;
    kernel::Term term;
};

// A goal beneath the quantifiers it leads with and the memberships it supposes
// of what they range over.
struct Opened {
    std::vector<kernel::Type> binders = {};
    std::vector<kernel::Proposition> memberships = {};
    const kernel::Proposition* inner = nullptr;      // beneath the quantifiers
    const kernel::Proposition* conclusion = nullptr; // beneath the memberships too
};

// Defined in generate_ranges.cpp.
std::vector<vir::Type> ranged_types(const vir::Module& module);
const vir::Type* membership_stated(const Body& body, const kernel::Proposition& premise,
                                   const std::vector<Candidate>& candidates);
// The same, where a statement cannot spell the membership because it quantifies
// over a collection's keys.
const vir::Type* unspelled_membership(const Body& body, const kernel::Proposition& premise,
                                      const std::vector<Candidate>& candidates);
// The variables in scope and the values of `arguments`, where they have one.
std::vector<Candidate> candidates_of(const Body& body, const std::vector<vir::Expr>& arguments);
Opened open_ranges(const Body& body, const kernel::Proposition& goal);
std::optional<kernel::ProofTerm> established_here(const Body& body, const kernel::Proposition& premise);
// `state` with the memberships it owes of `arguments` established in front of
// what it states, and beyond the definedness it states beside that, until what
// is left is what `reached` accepts.
std::optional<Instantiation> at_members(const Body& body, const std::vector<Candidate>& arguments, Instantiation state,
                                        const std::function<bool(const kernel::Proposition&)>& reached);

// Defined in law_evidence.cpp.
std::optional<Instantiation> named_evidence(const Body& body, const vir::ProofStep& step,
                                            const vir::Reference& reference, diagnostics::Engine& engine);

// Defined in generate_exact.cpp. `exact` with evidence stating the goal behind
// premises, each established where the statement stands (SPEC.md PROOF-016).
// Absent where no conclusion of the evidence is the goal; empty where one is
// and the statement was refused, which has been reported.
std::optional<std::optional<kernel::ProofTerm>> exact_in_scope(Body& body, const vir::ProofStep& step,
                                                               const vir::Reference& reference,
                                                               const std::vector<vir::Expr>& arguments,
                                                               const kernel::Proposition& goal,
                                                               diagnostics::Engine& engine);

// Defined in generate_inference.cpp. The arguments `apply` leaves out (SPEC.md
// 15.6.3): a term for each quantifier evidence for `available` states on the way
// to the conclusion that is `goal` at them, the outermost first. Preserve
// the intervening projections and implication eliminations in order.
enum class ApplicationStep : std::uint8_t { Premise, Left, Right };
struct InferredArguments {
    std::vector<kernel::Term> terms;
    std::vector<ApplicationStep> steps;
};
std::optional<InferredArguments> inferred_arguments(const Body& body, const kernel::Proposition& available,
                                                    const kernel::Proposition& goal, std::string& reason);

// Defined in generate_cases.cpp. Close a required premise over the actual
// scope, check the candidate in the ordinary kernel, and reopen it with the
// original binders and hypothesis evidence. No trusted premise is added by
// this operation. An implicated equality can be consumed only after all of
// its premises have been established by this procedure.
using ScopedCheckObserver = std::function<void(const kernel::Proposition&, const kernel::ProofTerm&, bool)>;
std::optional<kernel::ProofTerm> scoped_evidence(const kernel::Context& context, const kernel::Proposition& goal,
                                                 const std::vector<kernel::Type>& binders,
                                                 const std::vector<Standing>& standing,
                                                 const CaseAutomation* automation,
                                                 const ScopedCheckObserver& observe = {});

// Where a premise is the one that could not be established, `unproven` is set to
// it, for the diagnostic that refuses the statement.
bool discharge_named_premises(const kernel::Context& context, kernel::Proposition& proposition,
                              kernel::ProofTerm& evidence, const std::vector<kernel::Type>& binders,
                              const std::vector<Standing>& standing, const CaseAutomation* automation,
                              const kernel::Proposition* target = nullptr,
                              std::optional<kernel::Proposition>* unproven = nullptr);

inline std::vector<Standing> standing_assumptions(const Body& body) {
    std::vector<Standing> standing;
    standing.reserve(body.assumptions.size());
    for (std::size_t index = body.assumptions.size(); index > 0; --index) {
        standing.push_back(Standing{body.assumptions[index - 1].second,
                                    kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{
                                        static_cast<std::uint32_t>(body.assumptions.size() - index)})});
    }
    return standing;
}

// Defined in law_evidence.cpp. How a diagnostic names a written proof and the
// evidence a statement names: as its author declared it, so the body of a Law,
// which stands where that Law is declared, is the Law's and a Law is never
// called a proof (SPEC.md PROOFSRC-005).
std::string declared_as(const vir::Proof& proof, const Program& program);
std::string declared_as(const vir::Reference& evidence, const Program& program);

// The four that follow say, for a diagnostic and never for evidence, where an
// `expects` clause was written that a statement using `evidence` at `arguments`
// owes (SPEC.md CONTRACT-024, PROOF-016): a clause of the Law the evidence
// names, or of the Law the proof it names discharges. Each names a clause only
// where what the Law's clauses state of those arguments is, together, the
// premise at issue; none does where the evidence is no Law's, the Law states no
// premise or an argument is left out.
//
// `note`, then the clauses of `unproven`, the premise of the evidence that was
// not established where `body` stands. One clause is that premise. Of several,
// each is asked of what establishes premises there, on its own, and is named
// where that finds nothing for it.
std::vector<std::string> with_owed(const Body& body, const vir::Reference& evidence,
                                   const std::vector<vir::Expr>& arguments,
                                   const std::optional<kernel::Proposition>& unproven, std::string note);
// The same for the evidence of a claim that a runtime path cannot occur, where
// the facts of that path, `standing`, stand beneath `binders`.
std::vector<std::string> with_owed(const vir::Module& module, const Program& program, const DefinitionMap& definitions,
                                   const PathClaim& claim, const std::vector<kernel::Type>& binders,
                                   const std::vector<Standing>& standing, const CaseAutomation& automation,
                                   const std::optional<kernel::Proposition>& unproven, std::string note);
// What says whose premise `premise` is, a goal `step` leaves to statements that
// do not follow it, and which of its clauses do not stand where `body` does.
std::vector<std::string> open_premise(const Body& body, const vir::ProofStep& step, const vir::Reference& evidence,
                                      const std::vector<vir::Expr>& arguments, const kernel::Proposition& premise);
// The clauses `exact` owes where its evidence states `stated`, which concludes
// what `goal` does under a premise `goal` does not suppose; `introduced` is how
// many of the goal's binders both are stated beneath.
std::vector<std::string> unsupposed_preconditions(const Body& body, const vir::Reference& evidence,
                                                  const std::vector<vir::Expr>& arguments, std::size_t introduced,
                                                  const kernel::Proposition& stated, const kernel::Proposition& goal);

// Carry the checked definedness evidence inside the final kernel proof. A
// conjunction followed by elimination has the original conclusion, but both
// of its evidence branches are independently checked and serialized. No
// new assumption or term former is needed.
inline bool certify_instantiation(const Body& body, Instantiation& state, const source::SourceLocation& location,
                                  const std::string& name, diagnostics::Engine& engine) {
    if (!state.required)
        return true;
    auto evidence =
        scoped_evidence(body.context, *state.required, body.binders, standing_assumptions(body), body.automation);
    if (!evidence) {
        report(engine, diagnostics::Category::ProofFailure, location,
               "the arguments of '" + name + "' are not shown to be defined",
               "their application requires " + kernel::describe(*state.required));
        return false;
    }
    auto both = kernel::Proposition::conjunction(*state.required, state.proposition);
    auto joined = kernel::ProofTerm::conjunction_introduction(std::move(*evidence), std::move(state.term));
    state.term = kernel::ProofTerm::conjunction_elimination(std::move(both), std::move(joined), true);
    state.required.reset();
    return true;
}

void record_omission(const Body& body, const vir::CaseArm& arm, const vir::Reference& named,
                     const kernel::ProofTerm& absurd);

// `contradiction e;` closes the goal from evidence that the context cannot
// occur (GRAMMAR.md 5.6, SPEC.md CASE-011), and `omit label by contradiction e;`
// accounts for an omitted case the same way (GRAMMAR.md 5.7, CASE-004).
//
// The contradiction is between the named evidence and every premise standing
// here, which for an omitted case includes that case's own discriminator
// (CASE-013). It is established on its own, before the goal is looked at: the
// premises are refuted into `False`, which no goal takes part in, and only then
// is the goal closed from that by falsity elimination, whatever its shape. A
// goal that merely follows from the premises therefore establishes nothing
// here, so neither form can close a case whose goal happened to be provable
// while claiming the case cannot occur.
//
// The refutation is linear arithmetic whose certificate the kernel checks
// against constraints it states itself (CASE-014), and a context not shown
// contradictory is an ordinary unproven claim (CASE-005, CASE-015), never an
// impossibility.
inline std::optional<kernel::ProofTerm> prove_contradiction(Body& body, const vir::ProofStep& step,
                                                            const vir::ContradictionStep& contradiction,
                                                            const kernel::Proposition& goal,
                                                            diagnostics::Engine& engine,
                                                            const vir::CaseArm* omitted = nullptr) {
    // The goal's own quantifiers come first, as for every statement that names
    // evidence, because an argument may mention them. What stands beneath them
    // is closed whatever it is, so only the binders are kept.
    std::vector<kernel::Type> binders;
    under_quantifiers(goal, binders);
    const Underneath introduced(body, binders);

    const std::string& name = contradiction.evidence.name;
    std::optional<Instantiation> evidence = named_evidence(body, step, contradiction.evidence, engine);
    if (!evidence.has_value()) {
        return std::nullopt;
    }

    std::optional<Instantiation> instantiated =
        instantiate_evidence(body.proof, contradiction.evidence, std::move(*evidence), contradiction.arguments,
                             body.depth, body.definitions, body.program, engine);
    if (!instantiated.has_value() || !certify_instantiation(body, *instantiated, step.location, name, engine)) {
        return std::nullopt;
    }

    const auto standing = standing_assumptions(body);
    std::optional<kernel::Proposition> unproven;
    if (!discharge_named_premises(body.context, instantiated->proposition, instantiated->term, body.binders, standing,
                                  body.automation, nullptr, &unproven)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + name + "' does not establish an equality, so it cannot state a contradiction",
               with_owed(body, contradiction.evidence, contradiction.arguments, unproven,
                         "it establishes " + kernel::describe(instantiated->proposition) +
                             "; every application premise, including refinement membership, must be proven in this "
                             "scope"));
        return std::nullopt;
    }
    if (!arithmetic_fact(body.context, instantiated->proposition, body.binders)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + name +
                   "' establishes an equality linear arithmetic cannot state, so it cannot state a "
                   "contradiction",
               "it establishes " + kernel::describe(instantiated->proposition));
        return std::nullopt;
    }

    // Every standing premise, from the innermost out, so an omitted case's
    // discriminator is never the one left out.
    const kernel::Proposition established = instantiated->proposition;

    std::expected<kernel::ProofTerm, Unestablished> absurd = detail::refute(
        body.context,
        kernel::ArithmeticFact{established, kernel::Box<kernel::ProofTerm>{std::move(instantiated->term)}}, standing,
        body.binders, body.automation);
    if (!absurd.has_value()) {
        if (absurd.error().kind == Unestablished::Kind::Unreadable) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "the premises standing here cannot be stated as linear arithmetic, so no contradiction can be "
                   "read from them",
                   absurd.error().detail);
        } else if (omitted != nullptr) {
            report(engine, diagnostics::Category::ProofFailure, omitted->location,
                   "omitted case '" + omitted->label + "' is not shown to be impossible",
                   "'" + name + "' establishes " + kernel::describe(established) +
                       ", and no contradiction with the premises standing in that case, including its own "
                       "discriminator, was found");
        } else {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "'" + name + "' does not state a contradiction",
                   "it establishes " + kernel::describe(established) +
                       ", and no contradiction with the premises standing here was found");
        }
        return std::nullopt;
    }

    if (omitted != nullptr && body.omissions != nullptr) {
        record_omission(body, *omitted, contradiction.evidence, *absurd);
    }

    return quantify(binders, kernel::ProofTerm::falsity_elimination(std::move(*absurd)));
}

// Defined in generate_cases.cpp.
std::optional<kernel::ProofTerm> prove_cases(Body& body, const vir::ProofStep& step, const vir::CasesStep& cases,
                                             const kernel::Proposition& goal, diagnostics::Engine& engine);

std::optional<kernel::ProofTerm> prove_induction(Body& body, const vir::ProofStep& step,
                                                 const vir::InductionStep& induction, const kernel::Proposition& goal,
                                                 diagnostics::Engine& engine);

void discharge_path_claims(const vir::Module& module, const DefinitionMap& definitions, Program& program,
                           diagnostics::Engine& engine, const CaseAutomation& automation);

} // namespace cppl::obligations::detail::generation
