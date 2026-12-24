#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace cppl::elaboration {

// A declaration CPPL could not give formal meaning to, and why.
//
// The reason is kept rather than discarded so that a law depending on this
// declaration can explain itself instead of failing anonymously.
struct FunctionRejection {
    vir::SymbolId symbol;
    std::string name;
    std::string reason;
    source::SourceLocation location;
    // Whether the function is verified and its body is not a definition only
    // because it is not one return expression: what it calls is pure or
    // verified, and it holds no unsafe block. Only such a function may be
    // characterized by its contract (SPEC.md SPECEXPR-006).
    bool shape = false;
};

// The states one `cases`/`decompose` subject was found to have, or the cases
// an `induction` subject's principle has.
//
// This is a *record* of what the generic engine already decided while
// elaborating the statement, kept so that a non-compiling consumer -- the
// language server -- can offer exactly the labels the compiler would accept
// without running a decomposition of its own. Nothing reads it back into
// elaboration, and a stale or missing entry can only cost an editor
// suggestion: it is never proof-relevant (`AGENTS.md` 39, one engine).
struct SubjectStates {
    // Where the `cases`/`decompose` keyword was written.
    source::SourceLocation location;
    // The subject exactly as the author spelled it.
    std::string subject;
    // The resolved C++ type the provider recognized.
    std::string representation;
    // The provider that modeled it, for the editor to name its source.
    std::string provider;
    // True for a product (one `components(...)` arm), false for a sum.
    bool product = false;
    // True for `induction` (SPEC.md 21): the states are the principle's cases,
    // `zero` and `successor`, rather than a provider's partition of the value.
    bool induction = false;

    struct State {
        std::string label;
        // Suggested names in payload order, made distinct from enclosing
        // values and from each other before an editor inserts the arm.
        std::vector<std::string> binders;
        // The state completing the partition, which the engine derives by
        // negating the others rather than the provider supplying it.
        bool residual = false;
        // An arm or an omission of this statement denotes this state, as the
        // engine matched it: by the state its label resolves to, so an arm
        // spelled with an alias of the label covers it. Meaningful only when
        // `coverage_known`.
        bool covered = false;
        // The arm or omission the engine matched to this state, as written:
        // the label itself, or an alias of it. Empty when none covers it or
        // coverage is not known. An editor looks for it among the arms written
        // now, so a state stays accounted for while that arm is still there.
        std::string covered_by = {};
    };
    std::vector<State> states;
    // The engine matched every arm of the statement to a state and reached its
    // exhaustiveness check, so `covered` says which states have no arm. False
    // when elaboration stopped before that point, and for a product or an
    // `induction` left to automation, which have no such check.
    bool coverage_known = false;
};

// A name a proof statement uses, as elaboration resolved it: `exact p;`,
// `apply p;`, `rewrite h;`, `contradiction e;` in a proof or in a verified body,
// and the evidence an omitted case names. Editors navigate by these; nothing
// in the compiler reads them back, so they cannot change which proofs are
// accepted.
struct ResolvedName {
    enum class Kind : std::uint8_t {
        Proof,
        Law,
        TrustedLaw,
        // A name an earlier `assume` in the same body bound.
        Assumption,
    };
    Kind kind = Kind::Proof;
    std::string name;
    // Where the statement writes the name.
    source::SourceLocation at;
    // Where what it names is declared: the proof's or the Law's name, or the
    // name `assume` binds.
    source::SourceLocation declaration;
};

struct Result {
    vir::Module module;
    std::vector<FunctionRejection> rejected_functions;
    std::map<std::string, source::SourceLocation> required_index_definitions = {};

    // Why nothing stated earlier of a place holds of its value at a version
    // unsafe code may have left it at, by the function's symbol and that
    // version (`clangbridge::Function::unknown_causes`). For a diagnostic only,
    // so no part of the module (TRUST.md TCB-VIR-003).
    std::map<std::string, std::unordered_map<std::uint32_t, std::string>> unknown_causes = {};

    // Every name a proof statement uses that elaboration resolved, in the order
    // it resolved them.
    std::vector<ResolvedName> names;

    // One entry per `cases`/`decompose` statement whose subject a provider
    // modeled, in source order. Statements the provider boundary refused are
    // absent: there is nothing to suggest for a representation with no model.
    std::vector<SubjectStates> subject_states;

    // Laws an author wrote a proof for, where that proof was refused.
    //
    // The law is not left to be closed by the compiler's own strategy: an
    // author who wrote evidence has said how the law is to be established, and
    // a refused proof is a failure of the law, not an invitation to try
    // something else.
    std::vector<vir::LawId> laws_with_refused_proofs;

    // Each Law given formal meaning, by the C++ identity an application of it
    // inside a proposition names (SPEC.md LAW-003).
    std::map<std::string, vir::LawId> law_symbols;

    // Each function declared unsafe, once however often it is redeclared: the
    // index in `Syntax::unsafe_functions` of the first declaration that marks
    // it, in source order.
    std::vector<std::size_t> unsafe_functions;

    // How many `verified` declarations restated the contract of a function an
    // earlier declaration already marked verified (SPEC.md TU-003). Each is
    // accounted for by that function's one contract, never by one of its own.
    std::size_t redeclarations = 0;

    // How many verified members of class templates this unit instantiates at no
    // specialization, while it instantiates another member of the same class
    // (SPEC.md TEMPLATE-001). Each is named in a warning: nothing is proven of
    // it, and nothing in the unit uses it.
    std::size_t uninstantiated_members = 0;

    [[nodiscard]] const FunctionRejection* rejection(const vir::SymbolId& symbol) const;
};

struct Request {
    const frontend::Syntax& syntax;
    const frontend::Projection& projection;
    const clangbridge::TranslationUnit& unit;
    // The `__cplusplus` of the language mode the unit was analysed and is
    // compiled in, or 0 where none was established. From C++20 (202002) a
    // signed shift is defined for every operand its count is in range for;
    // in an earlier mode, or none, it owes what every mode defines
    // (SPEC.md ARITH-005, ARITH-014).
    std::uint32_t cplusplus = 0;
};

[[nodiscard]] std::optional<vir::Type> resolved_type(const clangbridge::Type& type);

// Connects C++L constructs to the C++ semantics Clang resolved, and produces
// the typed VIR those constructs mean (ARCHITECTURE.md 14).
//
// Elaboration is not a proof authority: everything it produces is checked
// later, and anything it cannot model is reported rather than approximated.
[[nodiscard]] Result elaborate(const Request& request, diagnostics::Engine& engine);

} // namespace cppl::elaboration
