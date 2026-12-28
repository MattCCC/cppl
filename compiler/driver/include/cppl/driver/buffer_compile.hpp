#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/coverage.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver {

// A request to run the CPPL compile pipeline over an in-memory buffer rather
// than a file already sitting on disk with stable content, e.g. a live
// editor document `cppl-lsp` owns (tools/cppl-lsp/README.md).
struct BufferCompileRequest {
    // A filesystem-realistic path for the buffer: used for #include
    // resolution relative to the file, and reported in diagnostics and
    // #line markers, exactly like a real input path would be. It need not
    // exist on disk; only its directory is used to resolve includes, and
    // Clang is pointed at a scratch copy of `text`, never at this path.
    std::string virtual_path;

    // The document's live text, exactly as the editor holds it right now.
    std::string text;

    // The Clang driver executable and any extra arguments (include paths,
    // defines, target flags, -std=) to preprocess and semantically check
    // the buffer with. Mirrors cppl::driver::Options::clang / arguments,
    // minus input/output selection, which this request supplies itself.
    std::string clang;
    std::vector<std::string> clang_arguments;

    // The verification interfaces the unit imports, as `--cppl-import-interface=`
    // names them to the CLI. Each is read and checked exactly as the CLI checks
    // it (SPEC.md TUBOUND-005), so a call to a function another unit proved is
    // verified against the record the build would use, and an interface that
    // cannot be used is reported and none of its contracts is available.
    std::vector<std::string> import_interfaces;

    // Stop once elaboration has resolved the names proof statements use
    // (BufferCompileOutcome::names), verifying nothing: what an index of a
    // workspace needs, at a fraction of a full compile's cost.
    bool stop_after_elaboration = false;

    // Why the buffer must not be verified, when its build compiles it with an
    // option `clang_arguments` leaves out that can change the target, data
    // model or ABI it is compiled for: what would be verified is then not what
    // the build verifies. The reason is reported as an error and the compile
    // stops once elaboration has resolved names, so nothing is proven. Empty
    // when nothing stands in the way (SPEC.md ARITH-014).
    std::string unverifiable;
    // Read the unit's law coverage off the same compile once its claims are
    // verified (BufferCompileOutcome::coverage), as `cppl check
    // --coverage` does. What is verified is the same either way.
    bool record_coverage = false;
};

// A contract of another unit a proven claim rests on, as the trust report names
// it (SPEC.md TUBOUND-006): the function, and the interface that recorded it.
struct ImportedRecord {
    std::string name;
    std::string origin;
};

using GoalBinder = diagnostics::GoalBinder;

// A report-only capability. Its parameter is the resolved declaration,
// and an absent extent denotes the one-object spelling.
struct MemoryAccessRecord {
    std::string kind;
    std::string parameter;
    std::string extent;
    source::SourceLocation location;
};

// What became of one proof obligation, as an editor shows it. A copy of the
// verdict's facts in words, taken after the kernel decided: nothing reads it
// back, and it can say PROVEN only where the verdict does.
struct ObligationRecord {
    obligations::Origin origin = obligations::Origin::LawProposition;
    // What it is about: a Law's or a proof's name, a verified function's.
    std::string subject;
    // Where the obligation is stated: a Law's or a proof's name, a clause, a
    // call.
    source::SourceLocation location;
    obligations::Status status = obligations::Status::Unresolved;
    // Why it is not proven, when it is not.
    std::string reason;
    // What produced the evidence the kernel accepted, when it did.
    std::string strategy;
    // The trusted Laws a proven claim rests on, by name: those its own evidence
    // names and those that reach it through a proof it uses, a verified function
    // it calls or a contract of another unit it was proven through (TRUST.md
    // TCB-REPORT-002).
    std::vector<std::string> premises;
    // The contracts of other units a proven claim rests on, directly or through
    // the verified functions it calls. Such a claim is never free of
    // assumptions (SPEC.md TUBOUND-014).
    std::vector<ImportedRecord> imported;
    // The rest of what the trust report says a proven claim rests on, each once,
    // wherever it arrives from: the standard-library models ("std::vector"), the
    // unsafe blocks ("file:line") and the runtime validations ("R at file:line")
    // (SPEC.md STDMODEL-018, RUNTIMECHECK-014; TRUST.md TCB-REPORT-004,
    // TCB-REPORT-005).
    std::vector<std::string> models;
    std::vector<std::string> unsafe;
    std::vector<std::string> validations;
    // For a Law's obligation: the written proof whose evidence was submitted
    // for it, which the verdict accepted or refused, and every proof that names
    // the Law. Such a proof has no obligation of its own; the Law's verdict is
    // what became of it.
    std::string written_proof;
    std::vector<std::string> naming_proofs;
    // The proposition the kernel was asked to accept.
    std::string goal;

    // What `cppl explain` says of it, read off the same goal: the obligation's
    // identity, as its diagnostic names it (empty for a trusted memory
    // proposition, which has none); the goal's leading quantifiers ("x: i32,
    // #0"), the premises its conclusion is stated under, and that conclusion,
    // each described as `goal` is; what the obligation compares, in the terms
    // the author wrote; and, when a search found values that make the goal
    // false, those values. All of it is description, taken after the kernel
    // decided: none of it is evidence, and a counterexample changes no status
    // (SPEC.md CEX-001, CEX-002).
    std::string id;
    std::vector<std::string> binders;
    std::vector<std::string> hypotheses;
    std::string conclusion;
    std::vector<std::string> explanation;
    std::string counterexample;
    std::vector<GoalBinder> variables = {};
    std::string memory_assumption_id = {};
    std::vector<MemoryAccessRecord> memory_accesses = {};
    bool floating_environment = false;
    // The goal as its author would write it: each fact it supposes, and what it
    // claims under them.
    std::vector<std::string> assumptions = {};
    std::string claim = {};
    std::string obligation_digest = {};
    std::optional<diagnostics::CounterexampleSearch> search = std::nullopt;
    // For a law's or a proof's obligation, where it was asked for: what each
    // written proof that names it has left to prove at every statement. One is
    // `accepted` only where the verdict says so, or the kernel checked it as a
    // proof of an instance.
    std::vector<obligations::ProofTrace> proofs = {};
};

// A claim the source makes -- a law, a proof with a proposition of its own, a
// proof of one instance of a law, or a verified function's contract -- and the
// obligations it stands or falls with.
struct ClaimRecord {
    obligations::ClaimKind kind = obligations::ClaimKind::Contract;
    std::string subject;
    source::SourceLocation location;
    // What became of the whole claim: PROVEN only where the trust report lists
    // it as a proven claim. Absent for an abstract function's contract, which
    // is stated for its overrides and claimed of nothing (SPEC.md CLASS-016).
    std::optional<obligations::Status> status = std::nullopt;
    // The content identity of what it states, in full, as the trust report
    // names it. Empty for a contract that is not proven.
    std::string identity = {};
    // For a contract: it holds only if the function returns (SPEC.md
    // CORRECT-006), or no path of its body returns normally.
    bool partial = false;
    bool vacuous = false;
    // Its obligations, as indices into the obligations recorded beside it. None
    // for a proof of a law instance, which the kernel checked where it was built.
    std::vector<std::size_t> obligations = {};
};

struct BufferCompileOutcome {
    // False when the pipeline itself could not run (preprocessing failed to
    // start, clang was not found, scratch files could not be written, ...).
    // A rejected/erroneous *program* is not a pipeline failure: its
    // diagnostics are in the engine like any other, and `ok` stays true.
    bool ok = true;

    // Whether the buffer was recognized as containing any C++L syntax at
    // all. When false, the buffer is ordinary C++ and was (or would be)
    // compiled directly by Clang with no projection involved
    // (ARCHITECTURE.md 81).
    bool has_cppl = false;

    // The preprocessed text `tokens` and `syntax` were recognized from. They
    // refer into it rather than copying it, so the outcome owns it, on the
    // heap, where moving the outcome cannot move it. Declared before them so
    // it is destroyed after them.
    std::unique_ptr<const std::string> text;

    // Set whenever recognition ran far enough to produce a result (i.e.
    // whenever preprocessing itself succeeded), independent of `has_cppl` or
    // whether later stages failed, so a caller such as the LSP's structural
    // linter can keep working from the same recognition the pipeline
    // performed instead of re-lexing the buffer itself.
    std::unique_ptr<frontend::TokenStream> tokens;
    std::unique_ptr<frontend::Syntax> syntax;

    // The states each `cases`/`decompose` subject was found to have, recorded
    // by the one generic engine while it elaborated them. Empty when the
    // pipeline stopped before elaboration, or when no statement's subject was
    // modeled by a provider. An editor reads this to offer exactly the labels
    // the compiler would accept; it never recomputes them.
    std::vector<elaboration::SubjectStates> subject_states;

    // What each name a proof statement uses resolved to: the proof, trusted
    // Law or `assume` it names and where that is declared. Empty when the
    // pipeline stopped before elaboration.
    std::vector<elaboration::ResolvedName> names;

    // Whether the pipeline reached verification, and what became of every
    // obligation it verified, in the order it verified them.
    bool verified = false;
    std::vector<ObligationRecord> obligations;
    std::vector<ClaimRecord> claims;
    // Which claims reference, exercise and constrain each entry, when
    // `record_coverage` asked for it and verification ran. Empty otherwise.
    LawCoverage coverage;
};

// Runs preprocess -> recognize -> project -> Clang parse -> elaborate ->
// obligations -> verify -> erase over a live buffer, exactly as
// cppl::driver::run_driver does for a file, except that the buffer is
// written to a scratch file first instead of already existing on disk with
// stable content (tools/cppl-lsp/README.md, "Projection and source
// mapping"). Every diagnostic produced by any stage is reported into
// `engine`: C++L syntax diagnostics, Clang semantic diagnostics (mapped
// through #line back to `request.virtual_path`), and elaboration/obligation
// diagnostics.
//
// This function never throws and never crashes on a malformed buffer,
// missing clang, or a broken #include: those are reported as diagnostics
// with `ok` left true, since the pipeline itself still ran to completion.
[[nodiscard]] BufferCompileOutcome compile_buffer(const BufferCompileRequest& request, diagnostics::Engine& engine);

// The `cppl-diagnostics-1` document `cppl check --cppl-json` prints for the same
// compile (docs/DEVELOPER_GUIDE.md, "Reading verification results as JSON"):
// what `compile_buffer` recorded in `outcome` and reported into `engine`,
// written by the command's own writer, so a tool reads an editor's compile as
// it reads the command's. Nothing is compiled again.
[[nodiscard]] std::string check_json(const BufferCompileOutcome& outcome, const diagnostics::Engine& engine);

} // namespace cppl::driver
