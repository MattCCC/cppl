// Laying out the arms of a proof's case analysis.

#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::formatter {

using detail::canonical_statement_header;
using detail::gap_begin;
using detail::gap_comments;
using detail::gap_on_line;
using detail::GapComments;
using detail::is_horizontal_or_newline;
using detail::kIndentWidth;
using detail::line_comments_end;
using detail::moved_line;
using detail::nested_block;
using detail::spans_overlap;
using detail::within_comment;

namespace detail {

source::ByteSpan nested_block(const frontend::ProofStatement& statement) {
    return statement.arms_span.length != 0 ? statement.arms_span : statement.body_span;
}

// A binding's header up to its right-hand side: `let h : P = ` with the written
// annotation kept byte for byte, or `let h = ` when none is written. A comment
// between two of its words stays between them.
std::string canonical_let_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                 const frontend::ProofStatement& statement, std::size_t column) {
    std::string header = "let";
    std::size_t cursor = statement.keyword.end();
    // `word` at `offset`, after what stands between it and the word before it.
    const auto append = [&](std::size_t offset, std::string_view word) {
        header += gap_on_line(text, comments, cursor, offset, column + kIndentWidth);
        header += word;
        cursor = offset + word.size();
    };
    append(statement.reference_span.offset, statement.reference);
    if (statement.proposition.length != 0) {
        append(gap_end(text, comments, cursor), ":");
        append(statement.proposition.offset, text.substr(statement.proposition.offset, statement.proposition.length));
    }
    append(gap_end(text, comments, cursor), "=");
    const bool body = statement.body_span.length != 0;
    header += gap_on_line(text, comments, cursor, body ? statement.body_span.offset : statement.value.offset,
                          body ? column : column + kIndentWidth);
    return header;
}

// A split's or an induction's header is its keyword, one space, its subject as
// written and one space: the '{' of its arms stands on the keyword's line
// wherever the source wrote it, below the subject too. The subject is an
// expression this layer does not lay out, so only the whitespace around it is
// replaced. After a line comment the '{' would be part of the comment, so it
// begins the next line, at the keyword's column.
std::string canonical_statement_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                       const frontend::ProofStatement& statement, std::size_t column) {
    if (statement.kind == frontend::ProofStatementKind::Let) {
        return canonical_let_header(text, comments, statement, column);
    }
    std::string header(text.substr(statement.keyword.offset, statement.keyword.length));
    const std::size_t begin = statement.keyword.end();
    const std::size_t end = std::max(begin, nested_block(statement).offset);
    const std::string_view written = text.substr(begin, end - begin);
    const std::size_t first = written.find_first_not_of(" \t\r\n");
    if (first != std::string_view::npos) {
        header += ' ';
        header += written.substr(first, written.find_last_not_of(" \t\r\n") - first + 1);
    }
    if (ends_in_line_comment(text, comments, end)) {
        header += '\n';
        header += std::string(column, ' ');
    } else {
        header += ' ';
    }
    return header;
}

// Every OUTERMOST Cases/Decompose/Induction statement directly in
// `statements` (a proof body's own top-level statements, never an arm's -
// those are visited only through their enclosing statement's own edit).
// Nested Cases/Decompose/Induction (SPEC.md 20.3: "Nested cases, decompose
// and induction are permitted") are deliberately NOT collected here as their
// own top-level region: `canonical_arm_block` already substitutes a nested
// statement's canonical block recursively while building its parent's
// replacement text, so a separate top-level edit for the same (now nested)
// byte span would overlap the parent's edit and violate the "edits are
// non-overlapping" contract every caller of this engine relies on.
void collect_arm_regions(const frontend::TokenStream& stream, const std::vector<frontend::ProofStatement>& statements,
                         std::vector<ArmRegion>& regions) {
    for (const frontend::ProofStatement& statement : statements) {
        if (nested_block(statement).length != 0) {
            regions.push_back(
                ArmRegion{&statement, layout_depth_at(stream, nested_block(statement).offset) * kIndentWidth});
        }
    }
}

} // namespace detail

namespace {

// The canonical arm header, up to the body's '{': `label`, then `(binders)`
// with no space before '(' when there are any (`proof_arm_binders_have_no_
// space_before_binding_parenthesis`), never invented empty parentheses when
// there are none
// (`valueless_residual_arm_has_no_invented_binder_parentheses`). A template-
// indexed label (`alternative<0>`) is already part of `arm.label`'s own span
// (recognizer.cpp reads the '<...>' into the label itself), so it is used
// verbatim rather than reconstructed. A comment before or after the `=>` stays
// there, and binders with a comment among them are used verbatim too. `column`
// is the arm's.
std::string canonical_arm_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                 const frontend::ProofArm& arm, std::size_t column) {
    // The arrow is read as two tokens, `=` and `>`, before the body's '{'.
    const std::size_t brace = arm.body_span.offset;
    const std::size_t arrow_end = gap_begin(text, comments, brace);
    const std::size_t arrow = gap_begin(text, comments, arrow_end - 1) - 1;
    const source::ByteSpan binders{arm.label.end(), gap_begin(text, comments, arrow) - arm.label.end()};
    const bool commented =
        std::ranges::any_of(comments, [&](source::ByteSpan comment) { return spans_overlap(comment, binders); });

    std::string header(text.substr(arm.label.offset, arm.label.length));
    if (commented) {
        header += text.substr(binders.offset, binders.length);
    } else if (!arm.binders.empty()) {
        header += '(';
        for (std::size_t i = 0; i < arm.binders.size(); ++i) {
            if (i != 0)
                header += ", ";
            header += arm.binders[i];
        }
        header += ')';
    }
    header += gap_on_line(text, comments, binders.end(), arrow, column + kIndentWidth);
    header += "=>";
    header += gap_on_line(text, comments, arrow_end, brace, column);
    return header;
}

// `omit label by contradiction e;` on one line, its statement copied as
// written, like every primitive proof statement, so its evidence reference and
// arguments survive unchanged. `column` is the omission's.
std::string canonical_omission(std::string_view text, const std::vector<source::ByteSpan>& comments,
                               const frontend::ProofArm& arm, std::size_t column) {
    std::string omission = "omit";
    std::size_t cursor = arm.omit_keyword.end();
    for (const source::ByteSpan word : {arm.label, arm.by_keyword, arm.discharge_span}) {
        omission += gap_on_line(text, comments, cursor, word.offset, column + kIndentWidth);
        omission += text.substr(word.offset, word.length);
        cursor = word.end();
    }
    return omission;
}

std::string canonical_arm_block(std::string_view text, const frontend::TokenStream& stream,
                                const frontend::ProofStatement& statement, std::size_t declaration_column);

// Whether the byte at `offset` stands inside a token that begins before it. A
// line break there is none between tokens: it is part of a string literal.
bool within_token(const frontend::TokenStream& stream, std::size_t offset) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    const auto next =
        std::ranges::upper_bound(tokens, offset, {}, [](const frontend::Token& token) { return token.span.offset; });
    if (next == tokens.begin()) {
        return false;
    }
    const source::ByteSpan span = std::prev(next)->span;
    return span.offset < offset && offset < span.end();
}

// An arm body's statements, those between its braces in `inside`, reindented
// one level past the arm header and with any nested Cases/Decompose/Induction
// statement replaced by its own canonical arm block. Primitive statements
// (`refl;`, `exact h;`, ...) and any comment between them are copied
// byte-for-byte from source, only their line's leading indentation changes
// (`proof_comments_are_preserved`,
// `primitive_proof_commands_remain_statements_not_call_syntax`), and each
// statement begins a line of its own, as a statement of a body clang-format
// lays out does: this layer lays out arms, it does not reflow proof-statement
// text clang-format never owned in the first place (C++L proof syntax, not
// C++).
std::string canonical_arm_body(std::string_view text, const frontend::TokenStream& stream, source::ByteSpan inside,
                               const std::vector<frontend::ProofStatement>& statements, std::size_t body_column) {
    const std::vector<source::ByteSpan>& comments = stream.comments();
    const std::string indent(body_column, ' ');
    std::string body;

    // Nested Cases/Decompose/Induction statements, in source order, so their
    // own already-canonical `arms_span` can be substituted into the copied
    // body text below instead of copied verbatim.
    // A binding without a body is among them too: its header is laid out as
    // one with a body is, and its right-hand side is copied as written.
    std::vector<const frontend::ProofStatement*> nested;
    for (const frontend::ProofStatement& statement : statements) {
        const bool binding = statement.kind == frontend::ProofStatementKind::Let && statement.value.length != 0;
        if (nested_block(statement).length != 0 || binding) {
            nested.push_back(&statement);
        }
    }

    // Where the line that holds `offset` ends: at a line break, at the next
    // statement of this body, which begins a line of its own, or where the
    // body does. A line break inside a token is part of a string literal, a raw
    // one or one continued with a backslash, and one inside a block comment is
    // part of the comment, so neither ends the line.
    const auto line_end = [&](std::size_t offset) {
        std::size_t end = inside.end();
        for (const frontend::ProofStatement& statement : statements) {
            if (statement.span.offset > offset && statement.span.offset < end) {
                end = statement.span.offset;
            }
        }
        std::size_t newline = text.find('\n', offset);
        while (newline < end && (within_token(stream, newline) || within_comment(comments, newline))) {
            newline = text.find('\n', newline + 1);
        }
        return std::min(newline, end);
    };

    // The source of [from, to) as lines at `body_column`: the source's own
    // leading whitespace on each line is replaced, nothing else is reflowed
    // (`moved_line`). A blank line is dropped rather than preserved, so
    // reformatting an already-canonical body (which itself has a structural
    // blank line right after '{' and right before '}', from the previous
    // pass's own layout) stays idempotent instead of accumulating one more
    // blank line on every pass.
    //
    // This runs on the copied segments only, never on a substituted nested
    // block. `canonical_arm_block` returns that block already laid out, with
    // its arms indented relative to their own statement; flattening it to a
    // single column here would discard exactly that structure and collapse a
    // nested `cases` onto one level.
    const auto copied_lines = [&](std::size_t from, std::size_t to) {
        std::string lines;
        for (std::size_t begin = text.find_first_not_of(" \t\r\n", from); begin < to;) {
            const std::size_t end = std::min(line_end(begin), to);
            const std::size_t last = text.find_last_not_of(" \t\r", end - 1);
            lines += indent;
            lines += moved_line(text, comments, {begin, last + 1 - begin}, body_column);
            lines += '\n';
            begin = text.find_first_not_of(" \t\r\n", end);
        }
        return lines;
    };

    std::size_t cursor = inside.offset;
    for (const frontend::ProofStatement* statement : nested) {
        // The copied run ends before the nested statement's keyword, and
        // `copied_lines` ends every line it emits with a newline. The
        // statement begins a line of its own with its header laid out as one
        // at the top of a proof body is (`canonical_statement_header`); the
        // substituted block opens with its '{' where that header ends.
        std::string leading = copied_lines(cursor, statement->keyword.offset);
        while (!leading.empty() && is_horizontal_or_newline(leading.back())) {
            leading.pop_back();
        }
        body += leading;
        body += leading.empty() ? "" : "\n";
        body += indent;
        body += canonical_statement_header(text, comments, *statement, body_column);
        if (nested_block(*statement).length == 0) {
            // The right-hand side through the end of its line, or up to the
            // next statement on that line.
            cursor = line_end(statement->span.end() - 1);
            body += text.substr(statement->value.offset, cursor - statement->value.offset);
            while (!body.empty() && is_horizontal_or_newline(body.back())) {
                body.pop_back();
            }
            body += '\n';
            continue;
        }
        body += canonical_arm_block(text, stream, *statement, body_column);
        // A comment on the line of the block's '}' stays there.
        const std::size_t close = nested_block(*statement).end();
        cursor = line_comments_end(text, comments, close);
        body += gap_comments(text, comments, close, cursor, body_column).same_line;
        body += '\n';
    }
    body += copied_lines(cursor, inside.end());

    while (!body.empty() && is_horizontal_or_newline(body.back())) {
        body.pop_back();
    }
    return body;
}

// The body of an arm or of a binding, `{ ... }`: its statements one level
// deeper than `column`, where its '}' stands. A comment on the line of the '{'
// stays there.
std::string canonical_body_block(std::string_view text, const frontend::TokenStream& stream, source::ByteSpan block,
                                 const std::vector<frontend::ProofStatement>& statements, std::size_t column) {
    const std::size_t open = block.offset + 1;
    const std::size_t begin = line_comments_end(text, stream.comments(), open);
    std::string laid_out = "{";
    laid_out += gap_comments(text, stream.comments(), open, begin, column).same_line;
    const std::string body =
        canonical_arm_body(text, stream, {begin, block.end() - 1 - begin}, statements, column + kIndentWidth);
    if (!body.empty()) {
        laid_out += '\n';
        laid_out += body;
    }
    laid_out += '\n';
    laid_out += std::string(column, ' ');
    laid_out += '}';
    return laid_out;
}

// The full `{ arm label(bindings) => { ... } ... }` block for one
// Cases/Decompose/Induction statement, arms separated by exactly one blank
// line, nested one level deeper than `declaration_column`. Comments between
// the arms keep their place relative to them (`gap_comments`).
std::string canonical_arm_block(std::string_view text, const frontend::TokenStream& stream,
                                const frontend::ProofStatement& statement, std::size_t declaration_column) {
    // A `let` body is one block of statements, laid out as an arm's body is.
    if (statement.kind == frontend::ProofStatementKind::Let) {
        return canonical_body_block(text, stream, statement.body_span, statement.body, declaration_column);
    }
    const std::size_t arm_column = declaration_column + kIndentWidth;
    const std::string arm_indent(arm_column, ' ');
    std::string block = "{";
    std::size_t previous = statement.arms_span.offset + 1; // just past the block's own '{'
    for (std::size_t i = 0; i < statement.arms.size(); ++i) {
        const frontend::ProofArm& arm = statement.arms[i];
        const GapComments gap = gap_comments(text, stream.comments(), previous, arm.span.offset, arm_column);
        block += gap.same_line;
        if (i > 0) {
            block += '\n'; // one blank line between consecutive arms
        }
        block += gap.lines;
        previous = arm.span.end();
        block += '\n';
        block += arm_indent;
        // An omitted case has no body and no braces, so it is one line
        // (GRAMMAR.md 5.7) rather than a header/body/close.
        if (arm.omitted) {
            block += canonical_omission(text, stream.comments(), arm, arm_column);
            continue;
        }
        block += canonical_arm_header(text, stream.comments(), arm, arm_column);
        block += canonical_body_block(text, stream, arm.body_span, arm.statements, arm_column);
    }
    // Comments after the last arm stand apart from it, like one more arm would.
    const GapComments trailing =
        gap_comments(text, stream.comments(), previous, statement.arms_span.end() - 1, arm_column);
    block += trailing.same_line;
    if (!trailing.lines.empty()) {
        block += '\n';
        block += trailing.lines;
    }
    block += '\n';
    block += std::string(declaration_column, ' ');
    block += '}';
    return block;
}

} // namespace

namespace detail {

std::optional<FormatEdit> make_arm_edit(std::string_view text, const frontend::TokenStream& stream,
                                        const ArmRegion& region) {
    std::string block = canonical_arm_block(text, stream, *region.statement, region.declaration_column);

    // Only widened forward: the subject/keyword right before `arms_span`
    // ('cases f ', 'induction n ') is ordinary declarator-adjacent text this
    // layer does not own, unlike a clause's leading separator. A comment on the
    // line of the '}' stays there. Trailing whitespace up to whatever follows
    // IS this block's to own, the same way `separator_after` owns a clause's
    // trailing separator - most often another '}' immediately closing the
    // enclosing arm/proof body, which needs its own line rather than sharing
    // this block's closing line.
    const source::ByteSpan written = nested_block(*region.statement);
    std::size_t end = line_comments_end(text, stream.comments(), written.end());
    block += gap_comments(text, stream.comments(), written.end(), end, region.declaration_column).same_line;
    const bool line_ends = ends_in_line_comment(text, stream.comments(), end);
    while (end < text.size() && is_horizontal_or_newline(text[end])) {
        ++end;
    }
    const source::ByteSpan widened{written.offset, end - written.offset};
    if (end < text.size() && text[end] == '}') {
        block += '\n';
        block +=
            std::string(region.declaration_column >= kIndentWidth ? region.declaration_column - kIndentWidth : 0, ' ');
    } else if (end < text.size() && (text[end] != ';' || line_ends)) {
        // Another statement of the same block, as follows a split on a runtime
        // path: it starts its own line.
        block += '\n';
        block += std::string(region.following_column.value_or(region.declaration_column), ' ');
    }

    if (text.substr(widened.offset, widened.length) == block) {
        return std::nullopt;
    }
    return FormatEdit{widened, std::move(block)};
}

} // namespace detail

} // namespace cppl::formatter
