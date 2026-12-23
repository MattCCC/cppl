// SPEC: ERASE-003, ERASE-004, ERASE-005, ERASE-016. Observe the input to
// projection: the written unit, each mathematical declaration math mode
// replaced in it with the fragment put in its place, and the syntax of the
// resulting program. This traversal has no access to the erasure plan,
// masks, lowered strings, analysis probes or emitted file.
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "evidence_io.hpp"
#include "math_mode.hpp"
#include "pipeline.hpp"
#include "refinement_snapshot.hpp"

#include <algorithm>
#include <cstddef>
#include <ios>
#include <locale>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail::refinement_snapshot {

using SourceTokens = std::vector<source::ByteSpan>;
struct TypeDeclaration {
    std::string name;
    std::string indices;
    std::string base;
    std::string predicate;
    bool validated;
};
// A runtime test, by the name and the place of the declaration it resolves
// to. Two scopes may each declare a refinement type of that name.
struct Validation {
    std::string name;
    std::size_t declared;
};
// The fragment math mode put in place of a mathematical declaration.
struct Fragment {
    std::string_view text;
};
struct SourceConstruct {
    source::ByteSpan span;
    // The tags of leaves with no fields are fixed by their syntax category.
    std::variant<std::string_view, TypeDeclaration, Validation, SourceTokens, Fragment> syntax;
};

void Writer::write(const SourceConstruct& x) {
    if (const auto* tag = std::get_if<std::string_view>(&x.syntax))
        record(*tag, x.span);
    else if (const auto* fragment = std::get_if<Fragment>(&x.syntax))
        record("MathematicalDeclaration", x.span, fragment->text);
    else if (const auto* type = std::get_if<TypeDeclaration>(&x.syntax))
        record("TypeDeclaration", x.span, type->name, type->indices, type->base, type->predicate, type->validated);
    else if (const auto* call = std::get_if<Validation>(&x.syntax))
        record("Validation", x.span, call->name, call->declared);
    else if (const auto* tokens = std::get_if<SourceTokens>(&x.syntax))
        record("IndexedType", x.span, *tokens);
    else
        out_.setstate(std::ios::failbit);
}

static SourceTokens source_tokens(const frontend::TokenStream& stream, source::ByteSpan part) {
    SourceTokens result;
    const auto& tokens = stream.tokens();
    auto at = std::ranges::lower_bound(tokens, part.offset, {}, [](const frontend::Token& t) { return t.span.offset; });
    for (; at != tokens.end() && at->kind != frontend::TokenKind::EndOfFile && at->span.end() <= part.end(); ++at)
        result.push_back(at->span);
    return result;
}

static std::string spelling(const frontend::TokenStream& stream, source::ByteSpan part) {
    std::string text;
    std::size_t end = part.offset;
    for (const auto span : source_tokens(stream, part)) {
        if (!text.empty() && span.offset != end)
            text += ' ';
        text += stream.spelling(span);
        end = span.end();
    }
    return text;
}

static bool write_source(Writer& writer, const std::string& path, std::string_view written,
                         const std::vector<math::Replacement>& replacements, const frontend::TokenStream& stream,
                         const frontend::Syntax& syntax) {
    std::vector<SourceConstruct> replaced;
    replaced.reserve(replacements.size());
    for (const auto& replacement : replacements)
        replaced.push_back({replacement.written, Fragment{replacement.fragment}});
    SourceTokens directives;
    directives.reserve(stream.directives().size());
    for (const auto& line : stream.directives())
        directives.push_back(line.span);
    std::vector<SourceConstruct> nodes;
    nodes.reserve(syntax.laws.size() + syntax.proofs.size() + syntax.verified_functions.size());
    for (const auto& law : syntax.laws)
        nodes.push_back({law.range.span, "LawDeclaration"});
    for (const auto& proof : syntax.proofs)
        nodes.push_back({proof.range.span, proof.inline_law ? "LawBody" : "ProofDeclaration"});
    for (const auto& pure : syntax.pure_markers)
        nodes.push_back({pure.keyword, "Pure"});
    for (const auto& function : syntax.unsafe_functions)
        nodes.push_back({function.keyword, "UnsafeFunction"});
    for (const auto& block : syntax.unsafe_blocks)
        nodes.push_back({block.keyword, "UnsafeBlock"});
    for (const auto& function : syntax.verified_functions) {
        nodes.push_back({function.keyword, "Verified"});
        if (function.clause_region.length != 0)
            nodes.push_back({function.clause_region, "Contract"});
    }
    for (const auto& loop : syntax.loops)
        if (loop.clause_region.length != 0)
            nodes.push_back({loop.clause_region, "LoopSpecification"});
    for (const auto& ghost : syntax.ghost_declarations)
        nodes.push_back({ghost.erased, "GhostDeclaration"});
    for (const auto& claim : syntax.path_contradictions)
        if (!claim.split)
            nodes.push_back({claim.span, "PathClaim"});
    for (const auto& split : syntax.path_splits)
        nodes.push_back({split.span, "PathSplit"});
    for (const auto& type : syntax.refinement_types)
        nodes.push_back({type.range.span, TypeDeclaration{type.name, type.indexed ? spelling(stream, type.indices) : "",
                                                          spelling(stream, type.base), spelling(stream, type.predicate),
                                                          !type.validator.empty()}});
    for (const auto& call : syntax.validations) {
        if (call.refinement_index >= syntax.refinement_types.size())
            return false;
        const auto& type = syntax.refinement_types[call.refinement_index];
        nodes.push_back({call.callee, Validation{type.name, type.range.span.offset}});
    }
    for (const auto span : frontend::dependent_type_spans(stream, syntax))
        nodes.push_back({span, source_tokens(stream, span)});
    std::ranges::sort(nodes, {}, [](const SourceConstruct& node) { return node.span.offset; });
    // Version 2: the program is the written unit with each replacement made.
    // Version 3: a runtime test names the declaration it resolves to.
    writer.record("ErasureSource", 3U, path, written, replaced, directives, nodes);
    return true;
}

} // namespace cppl::driver::detail::refinement_snapshot

namespace cppl::driver::detail {

std::string capture_erasure_source(const PipelineRequest& request, const PipelineOutcome& outcome,
                                   const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    std::ostringstream wire;
    wire.imbue(std::locale::classic());
    refinement_snapshot::Writer writer(wire);
    static const std::vector<math::Replacement> none;
    const auto& replacements = outcome.mathematical_text ? outcome.mathematical_text->replacements : none;
    if (!refinement_snapshot::write_source(writer, request.original_path, request.preprocessed_text, replacements,
                                           stream, syntax))
        return {};
    wire << '\n';
    return wire ? std::move(wire).str() : std::string{};
}

} // namespace cppl::driver::detail
