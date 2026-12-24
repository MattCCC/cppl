#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "evidence_io.hpp"
#include "pipeline.hpp"
#include "refinement_snapshot.hpp"

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <ios>
#include <locale>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail::refinement_snapshot {

// These are source locations, never the canonical C++ strings the projector
// and native validator share. Rocq constructs the replacement independently.
using Spans = std::vector<source::ByteSpan>;
struct AliasInput {
    source::ByteSpan name;
    Spans indices;
    Spans base;
    Spans predicate;
};
// `declared` is where the refinement type the test resolves to is declared.
struct ValidationInput {
    Spans tokens;
    std::size_t declared;
};
struct CarrierInput {
    Spans tokens;
    std::size_t arity;
};
struct SplitInput {};
struct ErasureRecipe {
    source::ByteSpan span;
    std::variant<AliasInput, ValidationInput, CarrierInput, SplitInput> input;
};

void Writer::write(const ErasureRecipe& x) {
    if (const auto* alias = std::get_if<AliasInput>(&x.input))
        record("Alias", x.span, alias->name, alias->indices, alias->base, alias->predicate);
    else if (const auto* validation = std::get_if<ValidationInput>(&x.input))
        record("Validate", x.span, validation->tokens, validation->declared);
    else if (const auto* carrier = std::get_if<CarrierInput>(&x.input))
        record("Carrier", x.span, carrier->tokens, carrier->arity);
    else if (std::holds_alternative<SplitInput>(x.input))
        record("Split", x.span);
    else
        out_.setstate(std::ios::failbit);
}

static Spans tokens_in(const frontend::TokenStream& stream, source::ByteSpan part) {
    Spans spans;
    const auto& tokens = stream.tokens();
    auto at = std::ranges::lower_bound(tokens, part.offset, {}, [](const frontend::Token& t) { return t.span.offset; });
    while (at != tokens.end() && at->kind != frontend::TokenKind::EndOfFile && at->span.end() <= part.end()) {
        spans.push_back(at->span);
        ++at;
    }
    return spans;
}

static bool write_unit(Writer& writer, const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                       std::string_view path, std::string_view runtime, const clangbridge::TranslationUnit* ast) {
    Spans directives;
    directives.reserve(stream.directives().size());
    for (const auto& line : stream.directives())
        directives.push_back(line.span);
    std::vector<ErasureRecipe> recipes;
    recipes.reserve(syntax.refinement_types.size() + syntax.validations.size() + syntax.path_splits.size());
    for (const auto& type : syntax.refinement_types) {
        recipes.emplace_back(type.range.span,
                             AliasInput{type.name_span, type.indexed ? tokens_in(stream, type.indices) : Spans{},
                                        tokens_in(stream, type.base), tokens_in(stream, type.predicate)});
    }
    for (const auto& call : syntax.validations) {
        if (call.refinement_index >= syntax.refinement_types.size())
            return false;
        recipes.emplace_back(call.callee,
                             ValidationInput{tokens_in(stream, call.callee),
                                             syntax.refinement_types[call.refinement_index].range.span.offset});
    }
    for (const auto& split : syntax.path_splits)
        recipes.emplace_back(split.span, SplitInput{});
    const auto carrier = [&](source::ByteSpan span) {
        const auto arity = frontend::dependent_arity(stream, span);
        if (!arity)
            return false;
        recipes.emplace_back(span, CarrierInput{tokens_in(stream, span), *arity});
        return true;
    };
    for (const auto& function : syntax.verified_functions) {
        if (auto result = frontend::canonical_dependent_result(stream, syntax, function);
            result && !carrier(result->span))
            return false;
        for (const auto& parameter : frontend::canonical_dependent_parameters(stream, syntax, function))
            if (!carrier(parameter.span))
                return false;
    }
    // In the order of the text. Their positions are sorted, so each recipe is
    // moved once.
    std::vector<std::size_t> order(recipes.size());
    std::ranges::generate(order, [next = std::size_t{0}]() mutable { return next++; });
    std::ranges::sort(order, {}, [&](std::size_t at) { return std::pair{recipes[at].span.offset, at}; });
    std::vector<ErasureRecipe> ordered;
    ordered.reserve(recipes.size());
    for (const auto at : order)
        ordered.push_back(std::move(recipes[at]));
    const auto proofs = erasure::proof_only_spans(syntax);
    // Version 2: a runtime test names the declaration it resolves to.
    if (ast)
        writer.record("ErasedExecution", 2U, path, stream.text(), runtime, proofs, directives, ordered, *ast);
    else
        writer.record("ErasureUnit", 2U, path, stream.text(), runtime, proofs, directives, ordered);
    return true;
}

} // namespace cppl::driver::detail::refinement_snapshot

namespace cppl::driver::detail {

bool capture_erased_ast(clangbridge::ParseRequest parse, const frontend::Projection& projection,
                        const frontend::Syntax& syntax, PipelineOutcome& outcome) {
    // Use the physical name offset in the erased buffer. A #line location
    // can name more than one declaration. Never select a proof probe here.
    parse.path = outcome.runtime_path;
    parse.content = projection.runtime;
    if (source::hash_bytes(*parse.content).to_hex() != outcome.runtime_digest)
        return false;
    parse.selection = {};
    parse.recover_bindings = false;
    parse.recover_contract_types = false;
    for (const auto& decl : projection.declaration_offsets) {
        std::size_t offset = decl.original;
        for (const auto& edit : projection.runtime_lowerings) {
            if (edit.span.offset > decl.original)
                break;
            if (edit.span.end() > decl.original || offset < edit.span.length)
                return false;
            offset = offset - edit.span.length + edit.text.size();
        }
        if (offset >= parse.content->size())
            return false;
        parse.selection.offsets.push_back(offset);
        if (std::ranges::contains(syntax.verified_functions, decl.original,
                                  &frontend::VerifiedFunction::function_offset))
            parse.selection.verified_offsets.push_back(offset);
    }
    auto runtime = clangbridge::parse(parse);
    if (!runtime || runtime->has_errors)
        return false;
    outcome.erased_ast = std::make_unique<clangbridge::TranslationUnit>(std::move(*runtime));
    return true;
}

bool record_erasure(const PipelineRequest& request, const PipelineOutcome& outcome) {
    if (!outcome.tokens || !outcome.syntax || outcome.erasure_source.empty())
        return false;
    // A plain unit has an identity projection. For a projected unit read
    // back the file selected for Clang and bind it to the checked bytes.
    std::string bytes;
    std::string_view runtime = request.preprocessed_text;
    if (outcome.has_cppl) {
        std::ifstream input(outcome.runtime_path, std::ios::binary);
        std::ostringstream copy;
        copy << input.rdbuf();
        if (!input || !copy)
            return false;
        bytes = std::move(copy).str();
        if (source::hash_bytes(bytes).to_hex() != outcome.runtime_digest)
            return false;
        runtime = bytes;
    }
    std::ostringstream wire;
    wire.imbue(std::locale::classic());
    refinement_snapshot::Writer writer(wire);
    if (!refinement_snapshot::write_unit(writer, *outcome.tokens, *outcome.syntax, request.original_path, runtime,
                                         outcome.erased_ast.get()))
        return false;
    wire << '\n';
    return wire && write_scratch_file(request.emit.evidence + ".source", outcome.erasure_source) &&
           write_scratch_file(request.emit.evidence + ".erasure", std::move(wire).str());
}

} // namespace cppl::driver::detail
