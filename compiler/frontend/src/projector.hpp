#pragma once

// The state the projection is built in, and the text helpers its passes
// share; each pass is defined in the projection_*.cpp file named for what it
// projects.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "formal_projection.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail::projector {

// Defined in projection.cpp.
const Directive* directive_at(const TokenStream& stream, std::size_t offset);

// Blanks `span` of `buffer`, a text of `stream`, keeping every newline and every
// preprocessor directive line within it byte for byte. Neither is C++L: a
// newline removed would move every line below it, and a `#pragma` or a line
// marker removed would change what Clang makes of everything after it (SPEC.md
// ERASE-005). `buffer` holds the stream's text from byte `base` on.
inline void blank(std::string& buffer, const source::ByteSpan& span, const TokenStream& stream, std::size_t base = 0) {
    const std::size_t end = std::min(span.end(), buffer.size());
    for (std::size_t offset = span.offset; offset < end; ++offset) {
        if (buffer[offset] == '\n') {
            continue;
        }
        if (const Directive* directive = directive_at(stream, base + offset); directive != nullptr) {
            offset = std::min(directive->span.end() - base, end) - 1;
            continue;
        }
        buffer[offset] = ' ';
    }
}

// Defined in projection.cpp.
bool lowering_moves_columns(const TokenStream& stream, const source::ByteSpan& span, const std::string& lowered);

std::string directives_within(const TokenStream& stream, const source::ByteSpan& span);

// Generated analysis text, and every run of it copied byte for byte from the
// scanned text, at offsets relative to the start of `text`.
struct Generated {
    std::string text;
    std::vector<Projection::Copy> copies;

    Generated& operator+=(std::string_view plain) {
        text += plain;
        return *this;
    }
    Generated& operator+=(const Generated& more) {
        for (const Projection::Copy& copy : more.copies) {
            copies.push_back(Projection::Copy{text.size() + copy.analysis, copy.original});
        }
        text += more.text;
        return *this;
    }
    // Appends the scanned text of `span`, recorded as a copy of it.
    void copy(const TokenStream& stream, const source::ByteSpan& span) {
        if (span.length != 0) {
            copies.push_back(Projection::Copy{text.size(), span});
        }
        text += stream.spelling(span);
    }
    [[nodiscard]] std::size_t size() const noexcept {
        return text.size();
    }
    [[nodiscard]] bool empty() const noexcept {
        return text.empty();
    }
};

struct Edit {
    source::ByteSpan span;
    std::string replacement;
    std::optional<std::size_t> specification_index = std::nullopt;
    // The place in `Projection::refinement_probes` of the probe it declares,
    // not that of the refinement type in the unit: a refused one has no probe.
    std::optional<std::size_t> refinement_probe = std::nullopt;
    std::vector<Projection::Copy> copies = {};
    // Whether it opens the declaration that stands at its offset, so that any
    // other text inserted there comes before it.
    bool opens_declaration = false;
    // The constraint of an abbreviated parameter is present in ordinary
    // C++ as well, even when analysis moves it to the template header.
    bool runtime_constraint = false;
    std::optional<Projection::ValidationLookup> validation_lookup = std::nullopt;
};

inline Edit generated_edit(const source::ByteSpan& span, Generated replacement,
                           std::optional<std::size_t> specification_index = std::nullopt,
                           std::optional<std::size_t> refinement_probe = std::nullopt) {
    return Edit{span, std::move(replacement.text), specification_index, refinement_probe,
                std::move(replacement.copies)};
}

// What stands in the analysis text for a placeholder written at `span`.
struct PlaceholderName {
    source::ByteSpan span;
    std::string name;
};

// Defined in projection.cpp.
Generated at_written_position(const TokenStream& stream, const source::ByteSpan& expression);

std::string resume_at(const TokenStream& stream, std::size_t offset);

std::string spelled_tokens(const TokenStream& stream, const source::ByteSpan& span);

source::ByteSpan token_extent(const TokenStream& stream, const source::ByteSpan& span);

// The analysis text gives every Law, and every proof, a home no ordinary C++
// can look into: a namespace with a reserved name, nested in the namespace the
// declaration is written in. A Law then has no runtime callable identity even
// for the analysis (SPEC.md ERASE-005, LAW-003): ordinary code never names
// that namespace and no using-directive ordinary code can see nominates it, so
// ordinary name lookup, overload resolution and argument-dependent lookup find
// exactly the declarations the runtime program has.
//
// Laws and proofs see one another as C++ scoping would have them see ordinary
// declarations: a site's namespace nominates the formal namespace of every
// enclosing namespace, and of every unnamed or inline namespace whose members
// those namespaces see, that an earlier site created. Each is named after its
// path, so the name is the same for the same namespace in every text that
// declares it, and no other namespace's formal namespace can answer to it.
struct FormalScopes {
    std::vector<std::string> laws;   // the text opening each Law's namespace
    std::vector<std::string> proofs; // and each proof's

    // A Law or a proof declared in a class stands in no formal namespace: it is
    // a member of its class, and what it states sees the formal namespaces its
    // class would. Its text here opens nothing, and these are the
    // using-directives the body of each of its declarations begins with.
    std::vector<std::string> law_directives;
    std::vector<std::string> proof_directives;
};

// Defined in projection_scopes.cpp.
FormalScopes formal_scopes(const TokenStream& stream, const Syntax& syntax, const ProjectionOptions& options);

void refuse_misplaced_directives(const TokenStream& stream, const Syntax& syntax,
                                 std::vector<diagnostics::Diagnostic>& diagnostics);

// Defined in domains.cpp: whether the scanned text writes `@Z` or `@N`, with a
// refusal of every other `@` domain spelling and of the names the analysis text
// gives the domains; the declarations the analysis text gives them; and the
// domains written into the analysis text, refused where the program run has
// them.
bool written_domains(const TokenStream& stream, std::vector<diagnostics::Diagnostic>& diagnostics);
std::string domain_prelude();
void substitute_domains(const TokenStream& stream, Projection& projection);

// Defined in entry_values.cpp: how many entry-value forms `old(...)` a clause
// writes; each such form of a postcondition's probe written as `$ol(...)`,
// and how many were; and the declaration of `$ol` the analysis text needs
// where any was (SPEC.md 11.4).
std::size_t entry_value_forms(const TokenStream& stream, source::ByteSpan clause);
std::size_t snapshot_entry_values(std::string& probe);
std::string entry_value_prelude();

// What project() builds a projection in: the scanned text and its syntax,
// the runtime text and the edits that make the analysis text, and the
// template header the declaration being emitted stands under. Each pass is
// one member, run in the order project() runs them.
struct Projector {
    Projector(const TokenStream& scanned, const Syntax& recognized, const ProjectionOptions& requested)
        : stream(scanned),
          syntax(recognized),
          options(requested),
          text(stream.text()) {
        projection.runtime.assign(text);
        edits.reserve(syntax.laws.size() + syntax.proofs.size() + syntax.pure_markers.size());
    }

    const TokenStream& stream;
    const Syntax& syntax;
    const ProjectionOptions& options;
    const std::string_view text;

    Projection projection;

    std::vector<Edit> edits;

    // The template header the declaration being emitted stands under, where it
    // has one. A contract clause may name the template's parameters, so its
    // probe has to be declared under the same header; laws and proofs are not
    // templated and leave this empty.
    std::string template_header;

    // Whether the declaration being projected is a template, as opposed to an
    // explicit specialization whose `template <>` declares no parameters. A
    // specialization's probes are ordinary functions: its arguments are fixed,
    // so there is nothing to specialize and nothing to instantiate.
    bool template_parameters = false;

    // The parameters of the declaration being projected whose types are written
    // with a placeholder, and the type parameter each stands for in the analysis
    // text, which names what C++ leaves unnamed.
    std::vector<PlaceholderName> placeholders;

    // Whether the declaration being projected is a member function with an
    // implicit object. Its probes are then members of the same class, stated
    // `const`: a contract is resolved in the scope the body sees, with `this`
    // and ordinary member lookup (SPEC.md CONTRACT-008), and reads the object
    // without writing it. A static member's probes are static members, which
    // the ordinary `static` prefix already declares inside a class.
    bool implicit_object = false;

    // Whether the declaration being projected is a member function without one:
    // a static member, or one with an explicit object parameter.
    bool static_probe = false;
    bool exported_probe = false;

    // Whether some postcondition's probe writes an entry value, `$ol(...)`,
    // whose declaration the analysis text then needs (entry_values.cpp).
    bool writes_entry_values = false;

    // What every generated declaration is introduced by. A templated probe at
    // namespace scope is not `static`: it is declared before the function and
    // defined after it, under the header that precedes both. Nor can a probe of
    // a member function with an implicit object be: it has one too.
    [[nodiscard]] bool templated() const {
        return template_parameters;
    }
    [[nodiscard]] std::string declaration_prefix() const {
        std::string prefix;
        if (templated()) {
            prefix += template_header;
            prefix += static_probe ? " [[maybe_unused]] static " : " [[maybe_unused]] ";
            return prefix;
        }
        if (implicit_object) {
            return {"[[maybe_unused]] "};
        }
        prefix += exported_probe ? "[[maybe_unused]] inline " : "[[maybe_unused]] static ";
        return prefix;
    }
    // What follows a probe's parameter list: `const` for a member function's
    // probe, which reads the implicit object and never writes it.
    [[nodiscard]] std::string probe_qualifier() const {
        return implicit_object ? std::string(" const") : std::string();
    }

    // The using-directives every generated body begins with: those of a
    // class-scope Law or proof (`FormalScopes`), and none for any other.
    std::string body_directives;

    // Defined in class_laws.cpp: the laws of a class a declaration of it may
    // name, the name the projection of one has, and the text of a declaration
    // naming them so.
    [[nodiscard]] std::vector<std::string_view> class_laws(const std::optional<ClassScope>& owner,
                                                           std::size_t offset) const;
    [[nodiscard]] std::string class_law_name(std::string_view name) const;
    Generated naming_class_laws(const Generated& stated, const std::vector<std::string_view>& names,
                                const source::SourceLocation& at);
    [[nodiscard]] Generated in_class_scope(const Generated& declarations, const source::ByteSpan& span) const;

    // A declaration becomes an ordinary C++ function stating the proposition it
    // carries, emitted where the declaration stood. Everything after this point
    // in the analysis text is C++ that Clang resolves on its own.
    // A contract clause of a unit compiled in the memory safety profile reads
    // the resource specification intrinsics (SPEC.md MEM-025); every other
    // proposition, and every clause outside the profile, does not.
    Generated emit(std::string_view name, const Generated& parameters, const source::ByteSpan& expression,
                   const source::SourceLocation& begin, std::uint32_t end_line, std::size_t* name_offset = nullptr,
                   std::string* proposition_name = nullptr, bool contract_clause = false,
                   const FormulaProjection* prepared = nullptr);
    Generated formal_parameters(source::ByteSpan written, const std::vector<DependentParameterProjection>& dependent,
                                const std::vector<source::ByteSpan>& defaults = {}) const;
    [[nodiscard]] std::string forced_probes(const VerifiedFunction& verified, const std::vector<std::string>& probes,
                                            const std::optional<std::string>& arguments,
                                            const source::SourceLocation& at) const;
    // Defined in projection_placeholders.cpp. Names the type parameter of each
    // placeholder in `written` after `stem`, writes it into the header at
    // `header`, or where that is empty into one before the declaration at
    // `declaration_offset`, and adds each to `names`; returns the header the
    // declaration then stands under.
    templates::Header introduce_placeholders(const std::vector<PlaceholderType>& written,
                                             const DeclaratorSuffix& suffix, const source::ByteSpan& header,
                                             std::size_t declaration_offset, const std::string& stem,
                                             std::vector<PlaceholderName>& names);
    // Whether `definition` is the body of the verified function at `index`,
    // which is declared without one.
    [[nodiscard]] bool defines_apart(const TemplateDefinition& definition, std::size_t index) const;
    Generated dependent_parameter_probes(source::ByteSpan written,
                                         const std::vector<DependentParameterProjection>& dependent,
                                         const std::vector<source::ByteSpan>& defaults, std::string_view suffix,
                                         std::uint32_t end_line, std::vector<MembershipProbe>& names,
                                         std::vector<std::string>* lists = nullptr);

    // A directive written inside the declaration follows the namespace, in the
    // namespace the declaration stands in, as it does in the program.
    [[nodiscard]] Generated in_formal_scope(const std::string& opening, const Generated& declarations,
                                            const source::ByteSpan& span) const;

    // A claim that a path cannot occur is proof syntax in runtime code. The
    // program keeps its `;`, so an empty statement stands where it was written
    // and whatever statement it was the body of still has one. Clang is given a
    // block at the same point instead, which resolves the evidence's arguments
    // in the scope the statement sees (SPEC.md VERIFIED-023).
    [[nodiscard]] std::string claim_marker(std::size_t index) const {
        return options.generated_prefix + "contradiction_" + std::to_string(index) +
               (options.unit_key.empty() ? "" : "_" + options.unit_key);
    }
    [[nodiscard]] Generated claim_block(const std::string& name, const ProofStatement& statement) const;

    // `pure`, `unsafe` and `ghost` markers.
    void project_markers();

    void project_refinements();

    void project_validations();

    void project_laws(const FormalScopes& formal);

    void project_proofs(const FormalScopes& formal);

    void project_contracts();

    void project_loops();

    void project_head_initializers();

    void project_path_claims();

    void project_path_splits();

    void project_explicit_instantiations();

    void assemble();
};

} // namespace cppl::frontend::detail::projector
