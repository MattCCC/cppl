#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/source/projection.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::frontend {

// The declaration stating the membership of a value whose type has a symbolic
// index (SPEC.md DEP-006), located where that type is written, which need not be
// the line its declaration starts on.
struct MembershipProbe {
    std::string name;
    source::SourceLocation location;
};

// What the name of the member function a class-scope Law is projected into has
// between the generated prefix and the Law's own name. Ordinary C++ cannot write
// the whole, so member lookup never finds the Law (SPEC.md LAW-008), and the
// bridge names the Law as it was written.
inline constexpr std::string_view kClassLawWord = "law_";

// The ordinary C++ function a Law is projected into so that Clang resolves its
// specification expression: name lookup, overload resolution, conversions and
// canonical types all come from Clang rather than from C++L (SPEC.md 7.3).
//
// It carries the Law's own name, so a proof can name it through C++ lookup, but
// it is declared in a formal namespace nested in its C++ scope that only the
// projections of Laws and proofs look into: ordinary C++ never finds a Law
// (GRAMMAR.md 46, SPEC.md LAW-008). A Law declared in a class is projected into
// a `const` member function of that class, under a name of its own
// (`kClassLawWord`).
struct SpecificationFunction {
    std::string name;
    std::size_t law_index = 0;

    // The generated function stating the Law's precondition, empty when the Law
    // has none. It is generated rather than named after the Law, because only
    // the Law's conclusion is what a proof names.
    std::string premise_name;
    // One per further `expects` clause, after the first, in source order; the
    // Law's premise is their conjunction with the first (SPEC.md CONTRACT-024).
    std::vector<std::string> further_premise_names = {};
    std::size_t analysis_offset = 0;    // name token in the physical analysis buffer
    std::string proposition_probe = {}; // unique projection identity, independent of #line
    std::vector<MembershipProbe> dependent_parameters = {};
};

// The ordinary C++ function a proof declaration's `proves` clause is projected
// into. Its body is the proposition the proof claims; the proof statements
// themselves are C++L and are never projected into C++.
struct ProofFunction {
    std::string name;
    std::size_t proof_index = 0;

    // One generated function per term the proof's statements instantiate their
    // references at, in written order. Each returns that term, so Clang decides
    // what the term denotes and what type it has.
    std::vector<std::string> argument_names;

    // One generated function per `assume` statement, in written order, stating
    // the proposition that statement names.
    std::vector<std::string> assumption_names;
    // Subjects and named labels of cases, in depth-first source order.
    std::vector<std::string> case_names;
    std::vector<MembershipProbe> dependent_parameters = {};

    // For a proof declared in a class, a member function of it with no
    // parameters: those the bridge gives it are the places of the object the
    // proof is stated of, which stand before the written ones in every function
    // above (SPEC.md LAW-006). Empty for a proof at namespace scope.
    std::string object_probe = {};
};

// The ordinary C++ functions a verified function's contract is projected into.
//
// The postcondition takes the verified function's parameters and one more, of
// its return type, named `result`. That is what makes `result` an ordinary name
// Clang resolves; it is never introduced into the program itself.
struct ContractFunctions {
    std::size_t function_index = 0;
    std::string postcondition_name;
    // One per further `ensures` clause, after the first, in source order, each
    // stated over the same parameters and `result` (SPEC.md CONTRACT-024).
    std::vector<std::string> further_postcondition_names = {};
    std::vector<std::string> precondition_names; // expects and invariant, in source order
    // One per component of the function's `decreases` measure, in order, each a
    // function of the parameters returning that component (SPEC.md 22.3).
    std::vector<std::string> measure_names;
    MembershipProbe dependent_result = {}; // unnamed where the result type is not dependent
    std::vector<MembershipProbe> dependent_parameters = {};
};

// The declaration a loop invariant is projected into: a generated `bool` local
// at the start of the loop body, initialized with the invariant, so Clang
// resolves it in the scope the loop head sees. It exists only in the analysis
// text, and the bridge reads it back as the loop's invariant rather than as a
// statement of the body.
// A loop clause resolved in the loop head's scope. An invariant is a condition;
// a measure is the integer expression of a `decreases` clause (SPEC.md 24.3).
struct LoopInvariantMarker {
    std::string name;
    std::size_t loop_index = 0;
    std::size_t function_index = 0;
    bool measure = false;
    source::SourceLocation location;
    // The form of an invariant that states an implication, an equivalence, or
    // a conjunction or disjunction of them (GRAMMAR.md 25, 29, 30). Such an
    // invariant is projected as the scaffolding a contract clause's formula is,
    // an `auto` local holding it, and the bridge builds its proposition from
    // this form. Any other invariant is one C++ condition, the `Expression`
    // form.
    source::ProjectionShape shape;
};

// The declarations a claim that a path cannot occur is projected into
// (SPEC.md VERIFIED-023): a block standing where the statement was written,
// holding a `bool` named `name` and then one declaration per argument of the
// evidence, `name` followed by `_argument_` and its position, initialized with
// that argument. Clang resolves each argument in the scope the statement sees,
// and the bridge reads the block back as the end of the path rather than as
// statements of the body. It exists only in the analysis text.
struct PathContradictionMarker {
    std::string name;
    std::size_t claim_index = 0; // into Syntax::path_contradictions
    std::size_t function_index = 0;
    source::SourceLocation location;
};

// The block a case split on a runtime path is projected into (SPEC.md
// CASE-017): a `bool` named `name`, then the subject bound as `name_subject`,
// each label that is an expression bound as `name_label_` and its arm's
// position, and one block per arm in written order. An arm's block opens with
// `name_arm_` and the arm's position, declares the arm's binders under the names
// written for them, and then holds the arm's nested splits and claims. A nested
// split is named after the one it stands in, `name_nested_` and its position
// among that split's nested splits. Clang resolves everything in the scope the
// statement sees, and the bridge reads the block back as a split of the path.
// It exists only in the analysis text.
struct PathSplitMarker {
    std::string name;
    std::size_t split_index = 0; // into Syntax::path_splits
    // Where a nested split stands in the written statement: an arm position and
    // a statement position in that arm, repeated for each level. Empty for the
    // statement itself.
    std::vector<std::uint32_t> route;
    std::size_t function_index = 0;
    source::SourceLocation location;
};

// The declaration an unsafe block is marked with (SPEC.md 26): a `bool` named
// `name` just inside the block's `{`, in the analysis text only. The body
// lowering reads it as the start of an unsafe region and does not lower the
// block's statements as a path. A nested block has none: it is part of the
// region that contains it.
struct UnsafeBlockMarker {
    std::string name;
    std::size_t block_index = 0; // into Syntax::unsafe_blocks
    std::optional<std::size_t> function_index;
    source::SourceLocation location;
};

// The statement a split marker was projected from.
[[nodiscard]] const ProofStatement* split_statement(const Syntax& syntax, const PathSplitMarker& marker);

// A formal equality is never represented by a C++ operator== or a fabricated
// Eq template. Its analysis-only probe asks Clang to resolve a two-parameter
// lambda call at the stated type. The bridge reads the resolved arguments,
// while the proposition itself is supplied by this explicit projection record.
struct PropositionProbe {
    std::string owner;
    std::string name;
    source::SourceLocation location;
    source::ProjectionShape shape;
};

// A refinement type's predicate, projected so Clang resolves it with `self`
// bound to a value of the base type and each index bound to its own parameter.
// The proposition itself is supplied by this record; the probe only asks Clang
// what the expression means (SPEC.md 17.1).
struct RefinementProbe {
    std::string name;  // the refinement type's own name
    std::string probe; // the generated function stating its predicate
    std::size_t refinement_index = 0;
    std::size_t index_count = 0; // parameters standing before `self`
    source::SourceLocation location;
    source::ProjectionShape shape;
    std::size_t alias_offset = 0;     // generated alias name in the analysis buffer
    std::size_t predicate_offset = 0; // function name in the same buffer
};

// A runtime-bearing C++L declaration and the canonical C++ it lowers to
// (`TRUST.md` 29.1). The text is recomputed from the declaration when erasure is
// checked, so the projector cannot put anything else in its place.
struct RuntimeLowering {
    source::ByteSpan span; // the declaration in the scanned text
    std::string text;      // the canonical C++ that replaces it
};

// Source arguments of a recognized dependent type, before its indices erase.
[[nodiscard]] std::optional<std::size_t> dependent_arity(const TokenStream& stream, source::ByteSpan type);

// One projector, two texts.
//
// `runtime` is the program: the scanned text with every proof-only span blanked
// and every runtime-bearing declaration replaced by the canonical C++ it means.
// `analysis` is the same text with those spans replaced by the specification
// functions Clang needs to resolve. Both come from the same spans in the same
// pass, so the runtime program C++L verifies and the runtime program Clang
// compiles cannot drift apart (ARCHITECTURE.md 8, 10).
//
// Blanking preserves every byte position and every line of the text that
// remains. A canonical lowering preserves every line and the column of what
// follows it, so no position moves,
// and introduces only the declaration C++ already has a spelling for, which is
// what keeps a C++17 target C++17 (COMPATIBILITY.md).
struct BindingProbe {
    std::string key;
    std::string subject;
    std::string label;
    std::size_t index = 0;
    bool product = false;
    source::SourceLocation location;
};

struct Projection {
    std::string analysis;
    std::string runtime;
    std::vector<SpecificationFunction> specification_functions;
    std::vector<ProofFunction> proof_functions;
    std::vector<ContractFunctions> contract_functions;
    std::vector<LoopInvariantMarker> loop_invariants;
    std::vector<PathContradictionMarker> path_contradictions;
    std::vector<PathSplitMarker> path_splits;
    std::vector<UnsafeBlockMarker> unsafe_blocks;
    std::vector<PropositionProbe> proposition_probes;
    std::vector<RefinementProbe> refinement_probes;
    // Where the probe of the unit's refinement type `refinement` stands in
    // `refinement_probes`. A refused refinement type has none, so the two lists
    // do not run in step.
    [[nodiscard]] std::optional<std::size_t> refinement_probe(std::size_t refinement) const;
    struct ValidationLookup {
        std::size_t validation;
        std::size_t type_use;
        std::size_t function_use;
    };
    std::vector<ValidationLookup> validation_lookups;
    std::vector<RuntimeLowering> runtime_lowerings;
    std::vector<BindingProbe> binding_probes;
    std::vector<diagnostics::Diagnostic> diagnostics;

    // Positions of executable declarations copied into the analysis buffer.
    // Presumed file/line/column are diagnostic labels and may be repeated by
    // #line. They cannot identify which declaration was actually selected.
    struct DeclarationOffset {
        std::size_t original = 0;
        std::size_t analysis = 0;
    };
    std::vector<DeclarationOffset> declaration_offsets;
    [[nodiscard]] std::optional<std::size_t> declaration_offset(std::size_t original) const;

    // Each run of the scanned text copied into `analysis` unchanged, in order.
    // A position in one text maps to the other only through these: anything
    // else in `analysis` was generated, and names the text it stands for only
    // through its line directives.
    struct Segment {
        std::size_t original = 0;
        std::size_t analysis = 0;
        std::size_t length = 0;
    };
    std::vector<Segment> segments;

    // Each run of the scanned text copied byte for byte into a declaration the
    // projector generated -- a Law's or a proof's parameters, the expression a
    // clause states -- at the analysis offset it was copied to, in the order the
    // projector wrote them. A run can be copied more than once: a proof's
    // parameters are copied into every probe it has. In a segment or a copy,
    // each mathematical domain `@Z` or `@N` is spelled `$Z` or `$N`, the name
    // the analysis text declares it under, at the same length (SPEC.md 19.1).
    struct Copy {
        std::size_t analysis = 0;
        source::ByteSpan original;
    };
    std::vector<Copy> copies;

    // Every run of `analysis` the program run does not have, in order: all the
    // projector generated, and each ghost declaration, which the analysis text
    // keeps as written and the runtime text blanks. Ordinary C++ found here
    // exists only in the program verified, so nothing it instantiates may
    // change what the C++ around it means (SPEC.md ERASE-019).
    std::vector<source::ByteSpan> proof_only;
};

struct ProjectionOptions {
    std::string generated_prefix = "__cppl_";
    std::string unit_key; // distinguishes generated names between units
    std::map<std::string, std::string> binding_types;
    std::set<std::size_t> void_functions = {}; // Clang-resolved return types
    // The type Clang deduced for each verified function whose return type is
    // written `auto`, by its index. Until it is known the projection states
    // every clause of the contract but the postcondition, whose `result` would
    // have no type, and no such projection is verified.
    std::map<std::size_t, std::string> deduced_results = {};
    // The memory safety profile the unit is compiled under (RFC 0031); under
    // `Ordinary` the projection is what it has always been (MSP-004).
    source::MemoryProfile profile = source::MemoryProfile::Ordinary;
    // Lookup only. The compiler never lowers the resulting AST into obligations.
    bool validation_lookup = false;
};

[[nodiscard]] Projection project(const TokenStream& stream, const Syntax& syntax, const ProjectionOptions& options);

// Whether the scanned text writes a C++L mathematical-domain token, `@` and a
// name, anywhere (SPEC.md WORD-004). Such a text is C++L even where it has no
// declaration C++L recognizes, so the projection decides what it means.
[[nodiscard]] bool writes_domain_tokens(const TokenStream& stream);

// The canonical C++ a refinement declaration lowers to (SPEC.md 17.8):
//
//     type R = T where (P);              ->  using R = T;
//     type R(I i) = T where (P);         ->  template <I i> using R = T;
//
// A declaration a validation expression of the unit names also lowers to its
// validator, on the same line: `static inline bool V(T self) { return P; }`
// (SPEC.md RUNTIMECHECK-021).
//
// Deterministic and derived from the declaration alone, so erasure can check the
// runtime program against it without trusting the projector. The result carries
// one newline per newline in the declaration and every directive line in it, and
// its last line is padded to the declaration's, so no line, directive or column
// after it moves (SPEC.md ERASE-017, ERASE-018). An index written
// without a type takes the base type.
[[nodiscard]] std::string canonical_lowering(const TokenStream& stream, const RefinementType& refinement);
// Recomputed by erasure from the written signature, never from projection
// metadata. The alias's indices are proof-only; the carrier itself is fixed.
[[nodiscard]] std::optional<RuntimeLowering> canonical_dependent_result(const TokenStream& stream, const Syntax& syntax,
                                                                        const VerifiedFunction& function);
[[nodiscard]] std::vector<RuntimeLowering> canonical_dependent_parameters(const TokenStream& stream,
                                                                          const Syntax& syntax,
                                                                          const VerifiedFunction& function);

// The canonical C++ a validation expression's `validate<R>` lowers to: the name
// of the validator R's declaration lowers to (SPEC.md RUNTIMECHECK-021), with a
// newline for each one the spelling had, padded to the spelling's length.
[[nodiscard]] std::string lowered_validation(const TokenStream& stream, const Syntax& syntax,
                                             const ValidationExpression& validation);

// The canonical C++ a case split on a runtime path lowers to: an empty statement
// where the split was written, so whatever statement it was the body of still
// has one (SPEC.md CASE-017, ERASE-016). Every byte is blank but its newlines
// and the last, which becomes the `;`, so no line or column below it moves.
[[nodiscard]] std::string erased_split(const TokenStream& stream, const PathCaseSplit& split);

} // namespace cppl::frontend
