// Laying out the arms of a proof's case analysis.

#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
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

using detail::apply_expression_edits;
using detail::canonical_premise_header;
using detail::canonical_statement_header;
using detail::end_column;
using detail::gap_begin;
using detail::gap_comments;
using detail::gap_on_line;
using detail::GapComments;
using detail::keeps_every_byte;
using detail::kIndentWidth;
using detail::nested_block;
using detail::one_line_header;
using detail::spans_overlap;

namespace detail {

source::ByteSpan nested_block(const frontend::ProofStatement& statement) {
    return statement.arms_span.length != 0 ? statement.arms_span : statement.body_span;
}

CpplStatement one_line_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                              const frontend::ProofStatement& statement) {
    if (statement.kind == frontend::ProofStatementKind::Assume) {
        return {statement.span, CpplStatement::Form::Name};
    }
    if (statement.kind == frontend::ProofStatementKind::Let && statement.value.length != 0) {
        const std::size_t begin = statement.span.offset;
        return {{begin, gap_begin(text, comments, statement.value.offset) - begin}, CpplStatement::Form::Assignment};
    }
    return {};
}

// `assume h : P;`, or a binding's header: `let h : P =`, or `let h =` where no
// annotation is written. The proposition is kept byte for byte, and a comment
// between two words stays between them.
std::string canonical_premise_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                     const frontend::ProofStatement& statement, std::size_t column) {
    std::string header(text.substr(statement.keyword.offset, statement.keyword.length));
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
    const std::size_t last = gap_end(text, comments, cursor);
    if (statement.kind == frontend::ProofStatementKind::Let) {
        append(last, "=");
        return header;
    }
    header += gap_on_line(text, comments, cursor, last, column + kIndentWidth);
    if (!ends_in_line_comment(text, comments, last)) {
        header.pop_back(); // no space parts a `;` from what it ends
    }
    header += ';';
    return header;
}

// A binding's header is followed by one space and the '{' of its body, by a
// comment before it, or by a line break after a line comment (`gap_on_line`). A
// split's or an induction's header is its keyword, one space, its subject as
// written and one space: the '{' of its arms stands on the keyword's line
// wherever the source wrote it, below the subject too. The subject is an
// expression this layer does not lay out, so only the whitespace around it is
// replaced. After a line comment the '{' would be part of the comment, so it
// begins the next line, at the keyword's column.
std::string canonical_statement_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                       const frontend::ProofStatement& statement, std::size_t column) {
    if (statement.kind == frontend::ProofStatementKind::Let) {
        const std::size_t brace = statement.body_span.offset;
        return canonical_premise_header(text, comments, statement, column) +
               gap_on_line(text, comments, gap_begin(text, comments, brace), brace, column);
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
void collect_arm_regions(const std::vector<frontend::ProofStatement>& statements, std::vector<ArmRegion>& regions) {
    for (const frontend::ProofStatement& statement : statements) {
        if (nested_block(statement).length != 0) {
            regions.push_back(ArmRegion{&statement});
        }
    }
}

void collect_block_statements(std::string_view text, const std::vector<source::ByteSpan>& comments,
                              const frontend::ProofStatement& statement, std::vector<CpplStatement>& statements) {
    using Form = CpplStatement::Form;
    const auto collect = [&](const std::vector<frontend::ProofStatement>& held) {
        for (const frontend::ProofStatement& nested : held) {
            if (nested_block(nested).length != 0) {
                statements.push_back({nested_block(nested), Form::Block});
                collect_block_statements(text, comments, nested, statements);
                continue;
            }
            const CpplStatement header = one_line_header(text, comments, nested);
            if (header.span.length != 0) {
                statements.push_back(header);
            }
            const std::size_t rest = nested.span.offset + header.span.length;
            statements.push_back({{rest, nested.span.end() - rest}, Form::Written});
        }
    };
    for (const frontend::ProofArm& arm : statement.arms) {
        if (!arm.omitted) {
            statements.push_back({arm.body_span, Form::Block});
            collect(arm.statements);
        }
    }
    collect(statement.body);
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

std::string canonical_arm_block(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                const frontend::ProofStatement& statement, std::size_t declaration_column,
                                std::size_t brace_column, const std::vector<FormatEdit>& cpp_edits);

// The bytes of `statement` from `begin` on, as clang-format lays them out
// (`collect_block_statements`) after the one at `begin`. What would change more
// than whitespace, as the parts of a long string literal do, is left as
// written: this layer adds no byte (`keeps_every_byte`).
std::string laid_out_from(std::string_view text, const frontend::ProofStatement& statement, std::size_t begin,
                          const std::vector<FormatEdit>& cpp_edits) {
    std::vector<FormatEdit> edits;
    std::ranges::copy_if(cpp_edits, std::back_inserter(edits), [&](const FormatEdit& edit) {
        return begin < edit.span.offset && edit.span.offset < statement.span.end() &&
               edit.span.end() <= statement.span.end() && keeps_every_byte(text, edit);
    });
    return apply_expression_edits(text, {begin, statement.span.end() - begin}, edits);
}

// The body of an arm or of a binding, `{ ... }`, whose '{' stands at
// `brace_column` and whose '}' at `column`: each statement on a line of its own
// one level deeper, laid out as one at the top of a proof's body is, and the
// comments between them in their places (`gap_comments`). A blank line between
// two statements is dropped.
std::string canonical_body_block(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                 source::ByteSpan block, const std::vector<frontend::ProofStatement>& statements,
                                 std::size_t column, std::size_t brace_column,
                                 const std::vector<FormatEdit>& cpp_edits) {
    const std::size_t body_column = column + kIndentWidth;
    std::string laid_out = "{";
    std::size_t previous = block.offset + 1; // just past the '{' or the last statement
    for (const frontend::ProofStatement& statement : statements) {
        const GapComments gap = gap_comments(text, comments, previous, statement.span.offset, body_column,
                                             end_column(laid_out, brace_column));
        laid_out += gap.same_line;
        laid_out += gap.lines;
        laid_out += '\n' + std::string(body_column, ' ');
        previous = statement.span.end();
        if (nested_block(statement).length != 0) {
            const std::string header = canonical_statement_header(text, comments, statement, body_column);
            laid_out += header;
            laid_out +=
                canonical_arm_block(text, comments, statement, body_column, end_column(header, body_column), cpp_edits);
        } else if (const source::ByteSpan header = one_line_header(text, comments, statement).span;
                   header.length != 0) {
            laid_out += canonical_premise_header(text, comments, statement, body_column);
            // What follows the last byte of the header: the right-hand side of
            // a binding after its `=`, nothing after the `;` of an assumption.
            laid_out += laid_out_from(text, statement, header.end() - 1, cpp_edits).substr(1);
        } else {
            laid_out += laid_out_from(text, statement, statement.span.offset, cpp_edits);
        }
    }
    const GapComments trailing =
        gap_comments(text, comments, previous, block.end() - 1, body_column, end_column(laid_out, brace_column));
    laid_out += trailing.same_line;
    laid_out += trailing.lines;
    laid_out += '\n';
    laid_out += std::string(column, ' ');
    laid_out += '}';
    return laid_out;
}

// The full `{ arm label(bindings) => { ... } ... }` block for one
// Cases/Decompose/Induction statement, arms separated by exactly one blank
// line, nested one level deeper than `declaration_column`. Its '{' stands at
// `brace_column`. Comments between the arms keep their place relative to them
// (`gap_comments`).
std::string canonical_arm_block(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                const frontend::ProofStatement& statement, std::size_t declaration_column,
                                std::size_t brace_column, const std::vector<FormatEdit>& cpp_edits) {
    // A `let` body is one block of statements, laid out as an arm's body is.
    if (statement.kind == frontend::ProofStatementKind::Let) {
        return canonical_body_block(text, comments, statement.body_span, statement.body, declaration_column,
                                    brace_column, cpp_edits);
    }
    const std::size_t arm_column = declaration_column + kIndentWidth;
    const std::string arm_indent(arm_column, ' ');
    std::string block = "{";
    std::size_t previous = statement.arms_span.offset + 1; // just past the block's own '{'
    for (std::size_t i = 0; i < statement.arms.size(); ++i) {
        const frontend::ProofArm& arm = statement.arms[i];
        const GapComments gap =
            gap_comments(text, comments, previous, arm.span.offset, arm_column, end_column(block, brace_column));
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
            block += canonical_omission(text, comments, arm, arm_column);
            continue;
        }
        const std::string header = canonical_arm_header(text, comments, arm, arm_column);
        block += header;
        block += canonical_body_block(text, comments, arm.body_span, arm.statements, arm_column,
                                      end_column(header, arm_column), cpp_edits);
    }
    // Comments after the last arm stand apart from it, like one more arm would.
    const GapComments trailing = gap_comments(text, comments, previous, statement.arms_span.end() - 1, arm_column,
                                              end_column(block, brace_column));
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

std::optional<FormatEdit> make_arm_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                        const ArmRegion& region, const std::vector<FormatEdit>& cpp_edits) {
    // What stands before the statement and after its '}' is clang-format's
    // (`lay_out_cpp`), a comment on the line of the '}' too.
    const source::ByteSpan written = nested_block(*region.statement);
    const std::size_t column = region.declaration_column;
    const std::size_t brace_column =
        end_column(canonical_statement_header(text, comments, *region.statement, column), column);
    std::string block = canonical_arm_block(text, comments, *region.statement, column, brace_column, cpp_edits);
    if (text.substr(written.offset, written.length) == block) {
        return std::nullopt;
    }
    return FormatEdit{written, std::move(block)};
}

} // namespace detail

} // namespace cppl::formatter
