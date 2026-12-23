// Laying out the clause blocks of declarations and loops, and proof blocks.

#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::formatter {

using detail::ClauseRegion;
using detail::ends_in_line_comment;
using detail::gap_comments;
using detail::gap_on_line;
using detail::GapComments;
using detail::keyword_spelling;
using detail::kIndentWidth;
using detail::predicate_text;
using detail::PredicateText;

namespace detail {

// The 0-based column (in bytes, not UTF-16 - indentation is always ASCII
// whitespace) of the first character of the line containing `offset`.
std::size_t line_start_column(std::string_view text, std::size_t offset) {
    std::size_t line_start = text.rfind('\n', offset == 0 ? 0 : offset - 1);
    line_start = (line_start == std::string_view::npos) ? 0 : line_start + 1;
    return offset - line_start;
}

// The 1-based line number containing `offset`.
std::size_t line_number(std::string_view text, std::size_t offset) {
    return static_cast<std::size_t>(
               std::count(text.begin(), text.begin() + static_cast<std::ptrdiff_t>(offset), '\n')) +
           1;
}

std::string_view keyword_spelling(frontend::ClauseKind kind) {
    switch (kind) {
        case frontend::ClauseKind::Decreases:
            return "decreases";
        case frontend::ClauseKind::Proves:
            return "proves";
        case frontend::ClauseKind::Ensures:
            return "ensures";
        case frontend::ClauseKind::Expects:
            return "expects";
        case frontend::ClauseKind::Invariant:
            return "invariant";
    }
    return "";
}

// The connectives `==>` and `<==>` and the match arrow `=>` reach the
// formatter as contiguous C++ tokens (GRAMMAR.md 3.1, 29). No valid C++
// writes those tokens adjacent, except an operator-function-id before a
// closing template angle, which stays C++.
std::vector<std::size_t> operator_joints(const frontend::TokenStream& stream) {
    const auto& tokens = stream.tokens();
    std::vector<std::size_t> joints;
    const auto adjacent = [&](std::size_t i) {
        return tokens[i].span.end() == tokens[i + 1].span.offset;
    };
    for (std::size_t i = 0; i + 1 < tokens.size(); ++i) {
        if ((i != 0 && tokens[i - 1].is_identifier("operator")) || !adjacent(i))
            continue;
        const std::string_view first = tokens[i].text;
        const std::string_view second = tokens[i + 1].text;
        const bool arrow = (first == "==" || first == "=") && second == ">";
        const bool equivalence =
            first == "<=" && second == "=" && i + 2 < tokens.size() && adjacent(i + 1) && tokens[i + 2].text == ">";
        if (arrow || equivalence)
            joints.push_back(tokens[i].span.end());
    }
    return joints;
}

bool splits_operator(const FormatEdit& edit, const std::vector<std::size_t>& joints) {
    return std::ranges::any_of(
        joints, [&](std::size_t joint) { return edit.span.offset <= joint && joint <= edit.span.end(); });
}

// Whether a predicate contains syntax that exists only in C++L, and so cannot
// be handed to clang-format.
//
// clang-format is a C++ tool. It reads a quantifier as a call followed by a
// braced initializer list, deleting the spacing SPEC.md 8 writes
// (`forall (T x) { P }` becomes `forall(T x){P}`), so a predicate spelling
// one keeps its source text and this layer does not claim Clang's authority
// (AGENTS.md 14) over syntax Clang does not have. Ordinary C++ predicates,
// member access `->` included, still go through Clang.
bool has_cppl_only_syntax(std::string_view predicate) {
    for (std::string_view quantifier : {"forall", "exists"}) {
        for (std::size_t at = predicate.find(quantifier); at != std::string_view::npos;
             at = predicate.find(quantifier, at + 1)) {
            const bool starts_word =
                at == 0 || (!std::isalnum(static_cast<unsigned char>(predicate[at - 1])) && predicate[at - 1] != '_');
            const std::size_t after = at + quantifier.size();
            const bool ends_word =
                after >= predicate.size() ||
                (!std::isalnum(static_cast<unsigned char>(predicate[after])) && predicate[after] != '_');
            if (starts_word && ends_word) {
                return true;
            }
        }
    }
    return false;
}

// Whether a directive's text spells C++L: syntax only C++L has, or a word
// that opens a C++L declaration or clause. clang-format lays a macro's body
// out as C++, and would respace `ensures (` as a call or part `==>` into `==`
// and `>` and an arm's `=>` into `=` and `>`, so such a directive is left
// exactly as written.
bool directive_spells_cppl(std::string_view directive) {
    if (has_cppl_only_syntax(directive) || directive.find("==>") != std::string_view::npos) {
        return true;
    }
    // The arrow of a match arm or a proof arm. C++ writes `=` before `>` in
    // its three-way comparison `<=>`, which is laid out as C++.
    for (std::size_t at = directive.find("=>"); at != std::string_view::npos; at = directive.find("=>", at + 1)) {
        if (at == 0 || directive[at - 1] != '<') {
            return true;
        }
    }
    for (const std::string_view word :
         {"verified", "law", "proof", "proves", "expects", "ensures", "decreases", "invariant"}) {
        for (std::size_t at = directive.find(word); at != std::string_view::npos; at = directive.find(word, at + 1)) {
            const std::size_t after = at + word.size();
            const bool starts_word =
                at == 0 || (!std::isalnum(static_cast<unsigned char>(directive[at - 1])) && directive[at - 1] != '_');
            const bool ends_word =
                after >= directive.size() ||
                (!std::isalnum(static_cast<unsigned char>(directive[after])) && directive[after] != '_');
            if (starts_word && ends_word) {
                return true;
            }
        }
    }
    return false;
}

std::string_view predicate_text(std::string_view text, source::ByteSpan span, const PredicateText& reformatted) {
    const auto found = reformatted.find(span.offset);
    if (found != reformatted.end()) {
        return found->second;
    }
    return text.substr(span.offset, span.length); // defensive fallback: never seen by the batch call
}

} // namespace detail

namespace {

// One clause, `expects (P)`. The predicate text is Clang's own clang-format
// output for that expression (`reformatted`): this layer relocates clauses, it
// never reimplements the expression spacing clang-format already owns. A
// comment between the keyword and its '(' stays between them.
std::string canonical_clause(std::string_view text, const std::vector<source::ByteSpan>& comments,
                             const frontend::Clause& clause, std::size_t column, const PredicateText& reformatted) {
    std::string written(keyword_spelling(clause.kind));
    written += gap_on_line(text, comments, clause.keyword.end(), clause.expression.offset - 1, column + kIndentWidth);
    written += '(';
    written += predicate_text(text, clause.expression, reformatted);
    written += ')';
    return written;
}

// Every clause on its own line, indented one level past the declaration,
// exactly as GRAMMAR.md's `verified`/`law`/loop-header examples show, in the
// order of the grammar. `span` runs from the token before the clauses to the
// one after them, and every comment in it keeps its place: one on the line of
// the declarator or of a clause's ')' stays on that line, with that clause
// where the grammar orders the clauses otherwise than the source does; one on
// a line of its own stands before the clause that follows it, or after the
// last one.
std::string canonical_clause_block(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                   source::ByteSpan span, const ClauseRegion& region,
                                   const PredicateText& reformatted) {
    const std::size_t column = region.declaration_column + kIndentWidth;
    std::vector<const frontend::Clause*> clauses = region.clauses;
    std::ranges::sort(clauses, {}, [](const frontend::Clause* clause) { return clause->keyword.offset; });

    struct Written {
        frontend::ClauseKind kind;
        std::string lines;
    };
    std::vector<Written> written;
    GapComments gap = gap_comments(text, comments, span.offset, clauses.front()->keyword.offset, column);
    std::string block = gap.same_line;
    for (std::size_t i = 0; i < clauses.size(); ++i) {
        const frontend::Clause& clause = *clauses[i];
        std::string lines = gap.lines;
        lines += '\n';
        lines += std::string(column, ' ');
        lines += canonical_clause(text, comments, clause, column, reformatted);
        const std::size_t next = i + 1 < clauses.size() ? clauses[i + 1]->keyword.offset : span.end();
        gap = gap_comments(text, comments, clause.expression.end() + 1, next, column);
        lines += gap.same_line;
        written.push_back({clause.kind, std::move(lines)});
    }
    std::ranges::stable_sort(written, {}, [](const Written& clause) {
        if (clause.kind == frontend::ClauseKind::Expects)
            return 0;
        if (clause.kind == frontend::ClauseKind::Invariant)
            return 1;
        return clause.kind == frontend::ClauseKind::Decreases ? 3 : 2;
    });
    for (const Written& clause : written) {
        block += clause.lines;
    }
    block += gap.lines;
    return block;
}

} // namespace

namespace detail {

bool is_horizontal_or_newline(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

// When `declaration_offset` is a `law`/`verified` declaration immediately
// preceded (across only whitespace) by a `template < ... >` header, the
// whitespace between the header's '>' and the declaration - i.e. GRAMMAR.md
// 39's "C++ owns template syntax" boundary. clang-format's own
// AlwaysBreakTemplateDeclarations: MultiLine style is free to join a short
// template header onto its declaration's line (verified directly), but a
// C++L declaration's own contract clauses already move it onto multiple
// lines below, so the header must stay on its own line too rather than
// crowding onto the same line as the declarator it introduces.
std::optional<source::ByteSpan> template_header_break(std::string_view text, std::size_t declaration_offset) {
    std::size_t begin = declaration_offset;
    while (begin > 0 && is_horizontal_or_newline(text[begin - 1]))
        --begin;
    if (begin == 0 || text[begin - 1] != '>') {
        return std::nullopt;
    }
    std::size_t depth = 0;
    std::size_t scan = begin - 1;
    std::size_t matched = text.size();
    while (true) {
        if (text[scan] == '>') {
            ++depth;
        } else if (text[scan] == '<') {
            --depth;
            if (depth == 0) {
                matched = scan;
                break;
            }
        }
        if (scan == 0) {
            break;
        }
        --scan;
    }
    if (matched >= text.size()) {
        return std::nullopt;
    }
    std::size_t keyword_end = matched;
    while (keyword_end > 0 && is_horizontal_or_newline(text[keyword_end - 1]))
        --keyword_end;
    constexpr std::string_view kTemplate = "template";
    if (keyword_end < kTemplate.size() || text.substr(keyword_end - kTemplate.size(), kTemplate.size()) != kTemplate) {
        return std::nullopt;
    }
    return source::ByteSpan{begin, declaration_offset - begin};
}

} // namespace detail

namespace {

// Whether the '{' at `brace` opens a namespace body, mirroring the
// recognizer's own `scope_kind_before` (recognizer.cpp): scan back to the
// token that decides what this brace is, stopping at whatever already ends a
// previous declaration/statement.
bool opens_namespace_body(const std::vector<frontend::Token>& tokens, std::size_t brace) {
    for (std::size_t cursor = brace; cursor > 0; --cursor) {
        const frontend::Token& token = tokens[cursor - 1];
        if (token.is_punctuator(";") || token.is_punctuator("{") || token.is_punctuator("}")) {
            return false;
        }
        if (token.is_identifier("namespace")) {
            return true;
        }
        if (token.is_identifier("class") || token.is_identifier("struct") || token.is_identifier("union") ||
            token.is_identifier("enum") || token.is_punctuator(")")) {
            return false;
        }
    }
    return false;
}

// Whether the '{' at `brace` opens a linkage specification's block, as in
// `extern "C" {`.
bool opens_linkage_block(const std::vector<frontend::Token>& tokens, std::size_t brace) {
    return brace >= 2 && tokens[brace - 1].is(frontend::TokenKind::StringLiteral) &&
           tokens[brace - 2].is_identifier("extern");
}

} // namespace

namespace detail {

// How many indent levels deep `offset` sits, independent of whatever column
// the raw, not-yet-canonically-indented source happens to place it at: one
// level per enclosing brace, except a namespace's own and a linkage
// specification's (this repo's convention, matched by
// `namespace_scope_indentation_is_respected_for_contract_clauses`: namespace
// scope and an `extern "C"` block do not indent their contents, class and
// block scope do - the same convention clang-format itself applies with
// NamespaceIndentation: None and its braces attached, which leave an extern
// block unindented). A loop, member function or Law nested inside
// a class/block cannot rely on its raw source column for this reason: this
// implementation's own indentation is the one authority, the same way
// clang-format is the authority for ordinary C++ block indentation.
std::size_t layout_depth_at(const frontend::TokenStream& stream, std::size_t offset) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    std::size_t depth = 0;
    std::vector<bool> counted; // per open brace still on the stack: did it add a level?
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (tokens[index].span.offset >= offset) {
            break;
        }
        if (tokens[index].is_punctuator("{")) {
            const bool counts = !opens_namespace_body(tokens, index) && !opens_linkage_block(tokens, index);
            if (counts) {
                ++depth;
            }
            counted.push_back(counts);
        } else if (tokens[index].is_punctuator("}") && !counted.empty()) {
            if (counted.back()) {
                --depth;
            }
            counted.pop_back();
        }
    }
    return depth;
}

// The column a case split on a runtime path starts at: the body's own depth,
// and one level more where the split is the unbraced body of `if`, `else`,
// `while`, `for` or `do`, as clang-format indents any other statement there.
std::size_t split_column(const frontend::TokenStream& stream, const frontend::ProofStatement& statement) {
    const std::size_t column = layout_depth_at(stream, statement.keyword.offset) * kIndentWidth;
    const std::vector<frontend::Token>& tokens = stream.tokens();
    const auto keyword = std::ranges::lower_bound(tokens, statement.keyword.offset, {},
                                                  [](const frontend::Token& token) { return token.span.offset; });
    if (keyword == tokens.begin()) {
        return column;
    }
    const auto before = static_cast<std::size_t>(keyword - tokens.begin()) - 1;
    if (tokens[before].is_identifier("else") || tokens[before].is_identifier("do")) {
        return column + kIndentWidth;
    }
    if (!tokens[before].is_punctuator(")")) {
        return column;
    }
    std::size_t depth = 0;
    for (std::size_t index = before + 1; index > 0; --index) {
        const frontend::Token& token = tokens[index - 1];
        if (token.is_punctuator(")")) {
            ++depth;
        } else if (token.is_punctuator("(") && --depth == 0) {
            const bool control =
                index >= 2 && (tokens[index - 2].is_identifier("if") || tokens[index - 2].is_identifier("while") ||
                               tokens[index - 2].is_identifier("for"));
            return control ? column + kIndentWidth : column;
        }
    }
    return column;
}

// One region per law/verified-function clause block and loop invariant
// block. `where` on a refinement type is deliberately never visited: it
// stays inline (the request is explicit about this).
std::vector<ClauseRegion> collect_regions(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    std::vector<ClauseRegion> regions;

    for (const frontend::LawDeclaration& law : syntax.laws) {
        if (law.clauses.empty()) {
            continue;
        }
        ClauseRegion region;
        region.declaration_column = layout_depth_at(stream, law.range.span.offset) * kIndentWidth;
        region.declaration_offset = law.range.span.offset;
        const source::ByteSpan first = law.clauses.front().keyword;
        const source::ByteSpan last = law.clauses.back().expression;
        region.span = widen_over_comments(stream, {first.offset, (last.end() + 1) - first.offset});
        for (const frontend::Clause& clause : law.clauses) {
            region.clauses.push_back(&clause);
        }
        regions.push_back(std::move(region));
    }

    // `syntax.unchecked_clauses` (a 'pure' function's clause this
    // implementation does not check - see the field's own doc comment) uses
    // the identical `VerifiedFunction` clause layout, so it is folded into
    // the same scan rather than duplicating it.
    for (const std::vector<frontend::VerifiedFunction>* group :
         {&syntax.verified_functions, &syntax.unchecked_clauses}) {
        for (const frontend::VerifiedFunction& verified : *group) {
            if (verified.clauses.empty()) {
                continue;
            }
            ClauseRegion region;
            region.declaration_column = layout_depth_at(stream, verified.keyword.offset) * kIndentWidth;
            region.declaration_offset = verified.keyword.offset;
            region.span = widen_over_comments(stream, verified.clause_region);
            for (const frontend::Clause& clause : verified.clauses) {
                region.clauses.push_back(&clause);
            }
            regions.push_back(std::move(region));
        }
    }

    for (const frontend::LoopSpecification& loop : syntax.loops) {
        if (loop.invariants.empty() && !loop.decreases) {
            continue;
        }
        ClauseRegion region;
        region.declaration_column = layout_depth_at(stream, loop.keyword.offset) * kIndentWidth;
        region.span = widen_over_comments(stream, loop.clause_region);
        for (const frontend::Clause& clause : loop.invariants) {
            region.clauses.push_back(&clause);
        }
        if (const std::optional<frontend::Clause>& decreases = loop.decreases; decreases.has_value()) {
            region.clauses.push_back(&*decreases);
        }
        regions.push_back(std::move(region));
    }

    return regions;
}

std::vector<ProofRegion> collect_proof_regions(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    std::vector<ProofRegion> regions;
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        if (proof.proves_keyword.length == 0) {
            continue;
        }
        ProofRegion region;
        region.declaration_column = layout_depth_at(stream, proof.range.span.offset) * kIndentWidth;
        region.span =
            widen_over_comments(stream, {proof.proves_keyword.offset,
                                         (proof.proposition.end() + 1) - proof.proves_keyword.offset});
        region.proves = {frontend::ClauseKind::Proves, proof.proves_keyword, proof.proposition,
                         proof.proposition_location};
        regions.push_back(std::move(region));
    }
    return regions;
}

// Extends `span` to swallow all adjacent whitespace. The replacement block
// this produces always supplies its own leading '\n' per clause and (via
// `separator_after`) its own trailing separator, so any whitespace already
// around the region - on the same line or wrapped onto new ones - is
// redundant and must not survive alongside it.
source::ByteSpan widen_over_whitespace(std::string_view text, source::ByteSpan span) {
    std::size_t begin = span.offset;
    while (begin > 0 && is_horizontal_or_newline(text[begin - 1])) {
        --begin;
    }
    std::size_t end = span.end();
    while (end < text.size() && is_horizontal_or_newline(text[end])) {
        ++end;
    }
    return source::ByteSpan{begin, end - begin};
}

} // namespace detail

namespace {

// What follows the last clause, canonically:
//   - a '{' (a definition's body) goes on its own line, back at the
//     declaration's own column, exactly as GRAMMAR.md's `verified`/`law`/
//     loop-header examples show the contract standing entirely apart from
//     the body it introduces;
//   - after a line comment, which would take it into the comment, anything
//     else goes on its own line, indented as the clauses are;
//   - a ';' (a declaration with no body, e.g. `law ...;`) gets nothing -
//     clang-format never puts a space before a statement/declaration
//     terminator, and this layer does not fight that rule;
//   - anything else, the ':' of a constructor's mem-initializers among them,
//     gets a single space.
// `block` is the clause block it follows.
std::string separator_after(std::string_view text, std::size_t offset, std::size_t declaration_column,
                            std::string_view block) {
    if (offset < text.size() && text[offset] == '{') {
        return "\n" + std::string(declaration_column, ' ');
    }
    if (ends_in_line_comment(block, frontend::lex(block, "").comments(), block.size())) {
        return "\n" + std::string(declaration_column + kIndentWidth, ' ');
    }
    return offset < text.size() && text[offset] == ';' ? "" : " ";
}

} // namespace

namespace detail {

// `std::nullopt` when the region is already canonical: idempotency
// (formatting twice equals formatting once) depends on never emitting a
// same-text replacement, since a no-op edit would still show up as "this
// region needs re-checking" to a caller diffing edit counts, and a real
// editor would show a needless no-op change in its undo history.
std::optional<FormatEdit> make_clause_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                           const ClauseRegion& region, const PredicateText& reformatted) {
    const source::ByteSpan widened = widen_over_whitespace(text, region.span);
    std::string block = canonical_clause_block(text, comments, widened, region, reformatted);
    block += separator_after(text, widened.end(), region.declaration_column, block);
    if (text.substr(widened.offset, widened.length) == block) {
        return std::nullopt;
    }
    return FormatEdit{widened, std::move(block)};
}

std::optional<FormatEdit> make_proves_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                           const ProofRegion& region, const PredicateText& reformatted) {
    return make_clause_edit(text, comments, {region.span, {&region.proves}, region.declaration_column}, reformatted);
}

bool spans_overlap(source::ByteSpan lhs, source::ByteSpan rhs) {
    return lhs.offset < rhs.end() && rhs.offset < lhs.end();
}

} // namespace detail

} // namespace cppl::formatter
