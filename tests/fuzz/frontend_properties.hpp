#pragma once

// Shared by the deterministic property suite and the persistent frontend target.
// A refusal at recognition or projection stops the pipeline just as in the driver.
// SPEC: CXX-001, SPECFAIL-001, ERASE-002, ERASE-017, ERASE-018, RUNTIMECHECK-021.
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::testing::frontend_properties {

using Violation = std::optional<std::string>;

inline bool within(source::ByteSpan span, std::size_t size) {
    return span.offset <= size && span.length <= size - span.offset;
}

inline bool same_diagnostics(const std::vector<diagnostics::Diagnostic>& first,
                             const std::vector<diagnostics::Diagnostic>& second) {
    return std::ranges::equal(first, second, [](const auto& a, const auto& b) {
        return !a.message.empty() && a.category == b.category && a.severity == b.severity && a.location == b.location &&
               diagnostics::render(a) == diagnostics::render(b);
    });
}

inline Violation check_mapping(std::string_view input, const frontend::Projection& projection) {
    const std::string_view analysis = projection.analysis;
    std::span<const source::ByteSpan> proof_only(projection.proof_only);
    std::size_t proof_end = 0;
    for (const auto& span : proof_only) {
        if (span.offset < proof_end || !within(span, analysis.size()))
            return "proof-only analysis spans must be in bounds and disjoint";
        proof_end = span.end();
    }
    std::size_t original_end = 0;
    std::size_t analysis_end = 0;
    for (const auto& part : projection.segments) {
        if (part.original < original_end || part.analysis < analysis_end || part.length == 0 ||
            !within({part.original, part.length}, input.size()) ||
            !within({part.analysis, part.length}, analysis.size()))
            return "a copied segment is empty, out of order or out of bounds";
        for (std::size_t i = 0; i < part.length; ++i) {
            const char from = input[part.original + i];
            const char to = analysis[part.analysis + i];
            if (from == to)
                continue;
            // SPEC: WORD-004, CXXTYPE-004. Only a mathematical domain in
            // proof-only text may use the analysis spelling with a dollar.
            const auto offset = part.analysis + i;
            while (!proof_only.empty() && proof_only.front().end() <= offset)
                proof_only = proof_only.subspan(1);
            if (from != '@' || to != '$' || proof_only.empty() || proof_only.front().offset > offset)
                return "a copied segment changed a source byte";
            const auto tail = analysis.substr(offset + 1);
            const auto name = tail.substr(
                0, tail.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"));
            if (!frontend::domain_name(name) || name.size() > proof_only.front().end() - offset - 1)
                return "only a proof-only mathematical domain can change spelling";
        }
        original_end = part.original + part.length;
        analysis_end = part.analysis + part.length;
    }
    for (const auto& declaration : projection.declaration_offsets) {
        if (declaration.original >= input.size() || declaration.analysis >= analysis.size() ||
            input[declaration.original] != analysis[declaration.analysis])
            return "a declaration offset does not map a character to itself";
    }
    return {};
}

// A runtime-bearing declaration can grow. Walk the two texts in lockstep
// between lowerings, without assuming that their absolute offsets agree.
inline Violation check_runtime(std::string_view input, const frontend::Projection& projection) {
    std::string_view remaining = projection.runtime;
    std::size_t cursor = 0;
    const auto blanks_only = [&](std::size_t end) {
        if (end < cursor || end - cursor > remaining.size())
            return false;
        for (const char written : input.substr(cursor, end - cursor)) {
            const char kept = remaining.front();
            if (kept != written && (written == '\n' || kept != ' '))
                return false;
            remaining.remove_prefix(1);
        }
        cursor = end;
        return true;
    };
    for (const auto& lowering : projection.runtime_lowerings) {
        const auto span = lowering.span;
        if (!within(span, input.size()) || !blanks_only(span.offset))
            return "invalid lowering interval or changed runtime text before it";
        if (!remaining.starts_with(lowering.text) ||
            std::ranges::count(input.substr(span.offset, span.length), '\n') != std::ranges::count(lowering.text, '\n'))
            return "a lowering changed its text or line count";
        cursor = span.end();
        remaining.remove_prefix(lowering.text.size());
    }
    if (!blanks_only(input.size()) || !remaining.empty())
        return "runtime projection changed text outside a lowering";
    return {};
}

// C++ [lex.digraph]. A token is read as it is written, except that a digraph
// is read as the bracket or brace it stands for.
inline std::string_view read_as(const frontend::Token& token, std::string_view written) {
    if (!token.is(frontend::TokenKind::Punctuator))
        return written;
    if (written == "<:")
        return "[";
    if (written == ":>")
        return "]";
    if (written == "<%")
        return "{";
    if (written == "%>")
        return "}";
    return written;
}

inline Violation examine(std::string_view input) {
    const auto stream = frontend::lex(input, "fuzz.cpp");
    const auto& tokens = stream.tokens();
    if (tokens.empty() || !tokens.back().is(frontend::TokenKind::EndOfFile))
        return "the token stream has no final EOF";
    std::size_t end = 0;
    for (const auto& token : tokens) {
        if (token.span.offset < end || !within(token.span, input.size()) ||
            token.text != read_as(token, stream.spelling(token.span)))
            return "tokens must retain their exact source spelling in non-overlapping order";
        if (token.is(frontend::TokenKind::EndOfFile)) {
            if (&token != &tokens.back() || token.span.offset != input.size() || token.span.length != 0)
                return "EOF must occur exactly once at the end of the source";
        } else if (token.span.length == 0 || token.file >= stream.files().size()) {
            return "a token has no spelling or refers to an unknown file";
        }
        end = token.span.end();
    }

    diagnostics::Engine engine;
    diagnostics::Engine again;
    const auto syntax = frontend::recognize(stream, engine);
    const auto repeated = frontend::recognize(stream, again);
    if (!same_diagnostics(engine.diagnostics(), again.diagnostics()))
        return "recognition diagnostics must be informative and repeatable";
    if (engine.has_errors())
        return {};

    const auto projection = frontend::project(stream, syntax, {});
    const auto repeat = frontend::project(stream, repeated, {});
    if (projection.analysis != repeat.analysis || projection.runtime != repeat.runtime ||
        !same_diagnostics(projection.diagnostics, repeat.diagnostics))
        return "recognition and projection must reproduce both texts and their diagnostics";
    if (std::ranges::any_of(projection.diagnostics,
                            [](const auto& diagnostic) { return diagnostic.severity == diagnostics::Severity::Error; }))
        return {};
    if (auto violation = check_mapping(input, projection))
        return violation;
    if (auto violation = check_runtime(input, projection))
        return violation;
    const auto erased = erasure::erase(stream, syntax, projection, engine);
    if (engine.has_errors() || !erased.report.preserved() || erased.runtime != projection.runtime ||
        erased.report.lowered_spans != projection.runtime_lowerings.size())
        return "erasure must validate the full runtime projection and account for every lowering";
    return {};
}

} // namespace cppl::testing::frontend_properties
