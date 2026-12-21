#pragma once

// The part of the compile pipeline that is common to every caller once
// preprocessed C++L text is available: recognize -> project -> parse with
// Clang -> elaborate -> generate obligations -> verify -> erase.
//
// The CLI (driver.cpp, compile_unit) and the LSP buffer path
// (buffer_compile.cpp, compile_buffer) differ only in how the preprocessed
// text is obtained: compile_unit shells out to `clang -E` against a real
// file and argv; compile_buffer writes a live editor buffer to a scratch
// file first. Everything from frontend::lex onward is identical, and lives
// here so the two callers cannot drift apart (AGENTS.md 14, 27).
//
// This header is a private implementation detail of cppl_driver: it is not
// installed and no other library includes it.

#include "cppl/artifact/interface.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/coverage.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/profile.hpp"
#include "math_mode.hpp"
#include "profile_inputs.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

struct PipelineRequest {
    // The preprocessed text, and the path it is reported as (the original
    // input for the CLI; the document's virtual path for the LSP).
    std::string_view preprocessed_text;
    std::string original_path;

    // What `original_path` holds when that is not the file on disk: a live
    // editor buffer. Tokens take the columns written there (the CLI leaves it
    // empty and the file is read).
    std::optional<std::string_view> original_text;

    // Let an editor keep the original recognition when lowering mathematical
    // declarations replaces the token buffer. The editor owns the backing text.
    std::function<void(frontend::TokenStream&&, frontend::Syntax&&)> retain_written;

    // Where scratch projections may be written (already created).
    std::filesystem::path scratch;
    std::string stem; // basename used for scratch file names

    // Clang invocation shared by preprocessing and semantic analysis, with
    // input/output selection already stripped (driver::base_arguments).
    std::string clang;
    std::vector<std::string> clang_arguments;
    // Query only for units whose contracts use library models. The CLI
    // and editor retain their own source and include search path.
    std::function<std::expected<std::string, std::string>()> library_macros;
    // The language the unit is compiled in. Recognition, the questions put to
    // the driver, the analysis and the runtime program all use it, so none of
    // them reads the unit in another mode than the one it is compiled in (RFC
    // 0032 CLI-002, CLI-008). Never `Language::Unsupported`, which is refused
    // before a unit is projected.
    Language language = Language::Cpp;
    // Whether the unit's `@` words are Objective-C's, as they are in a unit
    // compiled as Objective-C++ or as Objective-C (`reads_objective_c`).
    // Recognition then never takes one for C++L, so a unit compiled as
    // Objective-C is refused only for C++L it holds (RFC 0032 CLI-001).
    bool objective_c_words = false;

    // The memory safety profile the unit is compiled under (RFC 0031), handed
    // to the bridge and the projection. `Ordinary` changes nothing (MSP-004).
    source::MemoryProfile profile = source::MemoryProfile::Ordinary;

    // What the caller wants written of the unit, each to the path given and
    // only once the unit is verified and erased. Empty means none.
    struct Emission {
        std::string projection; // the runtime projection's text (--cppl-emit-projection)
        std::string evidence;   // the evidence the kernel accepted (--cppl-emit-evidence)
        // Whether to set the outcome's `laws`, for the verification interface
        // the caller writes (--cppl-emit-interface).
        bool laws = false;
        // Whether the unit's C++ module interface is written, from which the
        // units that import the module compile its inline functions themselves.
        bool module_interface = false;
    };
    Emission emit;

    // A diagnostic a caller wants reported, with an explanatory note, when
    // recognition produces non-empty C++L syntax before projection proceeds.
    // Lets the CLI reject a case recognition alone cannot rule out (a header,
    // or one compiled in a language CPPL does not verify, containing C++L constructs) without recognizing the text a
    // second time.
    struct Rejection {
        std::string message;
        std::string note;
    };
    // Called once recognition has produced non-empty C++L syntax. Returning
    // an engaged optional reports it as an UnsupportedSemantics error and
    // stops the pipeline there, as if projection had failed.
    std::function<std::optional<Rejection>(const frontend::Syntax&)> reject_if_cppl;

    // When true and the text has no C++L syntax at all, the pipeline still
    // runs a plain Clang parse over the preprocessed text and reports its
    // diagnostics, instead of returning immediately. The CLI does not need
    // this: an ordinary-C++ input is compiled for real by the native
    // compiler at the end of run_driver, so parsing it here too would be
    // redundant and could report through different flags than the final
    // compile uses. The LSP has no later "real compile" step of its own, so
    // it needs this pipeline to be the source of C++ diagnostics even for a
    // file with no C++L in it at all (tools/cppl-lsp/README.md: "Ordinary
    // C++ remains ordinary C++" -- the same semantic treatment it would get
    // through Clang).
    bool check_ordinary_cpp_with_clang = false;

    // Stop once elaboration has resolved the unit's names: what each name a
    // proof statement uses resolves to (PipelineOutcome::names), without
    // generating or verifying an obligation. An editor's index of the
    // workspace needs no more, and verification is the costly part.
    bool stop_after_elaboration = false;

    // The contracts of other units the verification interfaces this unit
    // imports record, already validated as artifacts (SPEC.md TUBOUND-003, TUBOUND-005).
    // Null when none were imported; a verified function declared and not
    // defined here is then refused, as it always was.
    const obligations::Imports* imports = nullptr;

    // Describe what every written proof has left to prove at each statement
    // (ObligationRecord::proofs). What is verified is the same either way.
    bool record_proof_states = false;
    bool record_dependencies = false;
    // Read the unit's law coverage off its VIR once verification has run
    // (PipelineOutcome::coverage). What is verified is the same either way.
    bool record_coverage = false;

    // Answers earlier proof searches found, offered to this unit's searches as
    // candidates the kernel checks again (TRUST.md 32.4). Null for none; it
    // changes how long verification takes and nothing it decides.
    automation::SearchCache* search_cache = nullptr;
};

struct PipelineOutcome {
    bool failed = false;
    bool has_cppl = false;

    // Set when has_cppl: the tokens and recognized syntax, so a caller such
    // as the LSP's structural linter can keep working from the same
    // recognition the compiler itself performed. Owned by the outcome so it
    // outlives the pipeline call.
    // Own the substituted buffer for as long as any token borrows it.
    std::unique_ptr<const math::LoweredUnit> mathematical_text;
    std::unique_ptr<frontend::TokenStream> tokens;
    std::unique_ptr<frontend::Syntax> syntax;

    // What the generic case engine decided each `cases`/`decompose` subject's
    // states were, for editors to offer. A byproduct of elaboration: no later
    // stage reads it back.
    std::vector<elaboration::SubjectStates> subject_states;

    // What each name a proof statement uses resolved to, for editors to
    // navigate by. Like `subject_states`, a byproduct nothing reads back.
    std::vector<elaboration::ResolvedName> names;

    // What became of every obligation verification decided, for editors.
    bool verified = false;
    std::vector<ObligationRecord> obligations;
    // The claims those obligations belong to.
    std::vector<ClaimRecord> claims;
    // Which claims name, exercise or constrain each entry, when asked for
    // (PipelineRequest::record_coverage). A description nothing reads back.
    LawCoverage coverage;
    std::vector<ProofNode> proof_graph;

    // The triple the unit was analyzed for, which is the one the driver
    // compiles it for (CompileTarget::effective). Empty before that is known.
    std::string target;

    // The runtime program's scratch path, when one was produced (has_cppl
    // and not failed before erasure). Empty otherwise.
    std::string runtime_path;
    // Frozen at recognition, before either projection exists.
    std::string erasure_source;
    // Independent runtime parse for paired formal captures only.
    std::unique_ptr<clangbridge::TranslationUnit> erased_ast;
    // Content identity of the checked erased bytes, not of the source path.
    // The runtime-domain scan compares its actual input against this digest.
    std::string runtime_digest;
    // Whether a contract of a function the unit defines is partial because of a
    // loop, so Clang must compile the runtime program without the assumption
    // that its loops end (SPEC.md CORRECT-007).
    bool loops_may_not_end = false;
    // What the memory safety profile's scan of the unit takes from its verification.
    ProfileInputs profile_inputs;

    // Every file the preprocessor read the unit from, as its line markers name
    // them, so a verification interface can record what the unit was verified
    // from (SPEC.md TUBOUND-005). Set whenever the text was lexed.
    std::vector<std::string> files;

    // The contracts this unit proved, as its verification interface records
    // them (SPEC.md TUBOUND-002). Set once verification has run.
    std::vector<artifact::Entry> exported;
    // The laws it proved, with their evidence, when asked for (Emission::laws),
    // and those that an interface has no room for.
    obligations::ExportedLaws laws;

    // Aggregate verification counts, for callers that report a trust summary
    // (the CLI). The LSP does not need these and may ignore them.
    struct Counters {
        std::size_t laws = 0;
        std::size_t proven = 0;
        std::size_t contracts_proven = 0;
        std::size_t partial_contracts_proven = 0;
        std::size_t loop_invariants_proven = 0;
        // Descent obligations discharged. Reported apart from invariants
        // because they are what makes a loop total rather than partial
        // (SPEC.md 23, CORRECT-006).
        std::size_t loop_measures_proven = 0;
        // Descent obligations of calls within a recursion group, which make
        // recursion total (SPEC.md TERMINATION-007).
        std::size_t call_measures_proven = 0;
        // Impossibility claims, each counted under its own origin: one checked
        // contradiction mechanism discharges both, but an omitted case and an
        // unreachable runtime path are different claims (SPEC.md CASE-012,
        // CASE-016).
        std::size_t omitted_cases_proven = 0;
        std::size_t impossible_paths_proven = 0;
        std::size_t call_preconditions_proven = 0;
        // Operations a verified body evaluates, each shown to have defined
        // behavior where it is evaluated (SPEC.md ARITH-009).
        std::size_t defined_operations_proven = 0;
        std::size_t proven_by_written_proof = 0;
        std::size_t proofs_proven = 0;
        std::size_t unresolved = 0;
        std::size_t trusted = 0;
        // Contracts of other units established from verification interfaces.
        // Never counted as proven here (SPEC.md TUBOUND-006).
        std::size_t contracts_imported = 0;

        // Every explicit trusted assumption the unit declares, named so the
        // trust report can list it rather than only count it (SPEC.md 27,
        // TRUST.md 25), and every proven claim with the trusted laws it rests
        // on (TRUST.md 35, 36.1). A claim proven outright rests on none.
        obligations::TrustClosure closure;

        // Every unsafe boundary the unit writes (SPEC.md 26): each outermost
        // unsafe block, with the verified function it stands in if any, and
        // each function declared unsafe. Listed whether or not a proven claim
        // rests on it, so the report can say where guarantees stop.
        using UnsafeBoundary = driver::UnsafeBoundary;
        std::vector<UnsafeBoundary> unsafe_boundaries;
    } counters;
};

// Runs recognize -> project -> Clang parse -> elaborate -> obligations ->
// verify -> erase over already-preprocessed text. Every diagnostic (C++L
// syntax, Clang semantic, elaboration, proof) is reported into `engine`.
//
// Returns early with has_cppl == false, failed == false when the text has no
// C++L syntax at all: ordinary C++ is not this pipeline's concern past
// recognition (compile_unit's existing behaviour, preserved exactly).
[[nodiscard]] PipelineOutcome run_pipeline(const PipelineRequest& request, diagnostics::Engine& engine);

// The refusal of a unit that holds C++L and is compiled in a language CPPL
// does not verify, as the CLI and the editor both report it (RFC 0032
// CLI-001, CLI-024). An input with no `type` is a document named as a file
// the CLI does not read, such as a `.c` or `.m` file, which the editor is
// given all the same.
[[nodiscard]] PipelineRequest::Rejection unsupported_language(const Input& input);

} // namespace cppl::driver::detail
