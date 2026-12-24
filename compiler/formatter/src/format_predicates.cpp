// The predicates of a unit, laid out by one run of clang-format, and what that
// run says of a refinement: whether its `where (P);` fits on the line of its
// base type, and how it reads on a line of its own (GRAMMAR.md 49).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::formatter::detail {

namespace {

// What stands for a refinement in the text clang-format is given. C++ has no
// `where`, but `while` is as long and takes an expression as it does. It stands
// there twice, at the column of `where`, from which the lines of a block
// comment are moved: after a name as wide as the declaration is up to its
// `where` on one line, whose line clang-format joins it to where both fit, and
// below a line that a comment ends, where it is laid out on a line of its own.
// A comment behind the declaration takes room on its last line, as in C++.
//
//     xxxxxxxxxx =
//             while (P); // ...
//
//     x=//
//             while (P); // ...
//
struct StandIn {
    std::size_t tail = 0; // the refinement's place among `PredicateLayout::refinements`
    source::ByteSpan declaration;
    source::ByteSpan where; // `where (P);`
    source::ByteSpan predicate;
    std::string trailing;     // the comment behind it, on its last line
    std::size_t column = 0;   // where `where` stands on the line of the base type
    std::string line_break;   // before each `while`, and its indentation
    std::size_t joined = 0;   // the first `while`, as an offset in the text given
    std::size_t own_line = 0; // the second
    std::size_t end = 0;      // of what is given for the declaration
};

constexpr std::string_view kWhere = "where";
constexpr std::string_view kWhile = "while";
constexpr std::string_view kLineAbove = "x=//";

// The tail of each refinement of the unit, as written, and what stands for the
// refinement. Nothing does for one that holds a directive or whose `;` is not
// written yet: it stays as written.
std::vector<StandIn> refinement_stand_ins(const LayoutReading& reading, std::string_view text,
                                          std::vector<RefinementTail>& tails) {
    const std::vector<source::ByteSpan>& comments = reading.stream.comments();
    std::vector<StandIn> stand_ins;
    for (const frontend::RefinementType& refinement : reading.syntax.refinement_types) {
        const std::size_t where = refinement.where_keyword.offset;
        const std::size_t begin = declaration_start(reading, refinement.keyword.offset);
        const std::size_t end = std::max(refinement.range.span.end(), refinement.predicate.end() + 1);
        const std::size_t tail = gap_begin(text, comments, where);
        const source::ByteSpan declaration{begin, end - begin};
        tails.push_back({.span = {tail, end - tail},
                         .column = line_start_column(text, begin),
                         .text = std::string(text.substr(tail, end - tail))});
        if (refinement.range.span.length == 0 ||
            std::ranges::any_of(reading.stream.directives(), [&](const frontend::Directive& directive) {
                return spans_overlap(directive.span, declaration);
            })) {
            continue;
        }
        const std::string up_to_where = gap_on_line(text, comments, begin, where, kIndentWidth);
        stand_ins.push_back(
            {.tail = tails.size() - 1,
             .declaration = declaration,
             .where = {where, end - where},
             .predicate = refinement.predicate,
             .trailing = gap_comments(text, comments, end, gap_end(text, comments, end), 0, 0).same_line,
             .column = end_column(std::string_view(up_to_where).substr(1), 0),
             .line_break = '\n' + std::string(line_start_column(text, where), ' ')});
    }
    return stand_ins;
}

bool inside_any(const std::vector<source::ByteSpan>& spans, source::ByteSpan inner) {
    return std::ranges::any_of(
        spans, [inner](source::ByteSpan span) { return span.offset <= inner.offset && inner.end() <= span.end(); });
}

// Blanks in `text` the line breaks between two tokens of `span`, but for those
// in `kept`: where a predicate breaks is clang-format's to say. One beside a
// comment stays, as it does in a C++ expression.
void blank_line_breaks(std::string& text, const frontend::TokenStream& stream, source::ByteSpan span,
                       const std::vector<source::ByteSpan>& kept) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    auto token = std::ranges::lower_bound(tokens, span.offset, {},
                                          [](const frontend::Token& candidate) { return candidate.span.offset; });
    for (; token != tokens.end() && std::next(token) != tokens.end(); ++token) {
        const source::ByteSpan gap{token->span.end(), std::next(token)->span.offset - token->span.end()};
        if (gap.end() >= span.end()) {
            break;
        }
        if (stream.spelling(gap).find_first_not_of(" \t\r\n") == std::string_view::npos && !inside_any(kept, gap)) {
            std::replace(text.begin() + static_cast<std::ptrdiff_t>(gap.offset),
                         text.begin() + static_cast<std::ptrdiff_t>(gap.end()), '\n', ' ');
        }
    }
}

// `given` with what stands for each refinement in its place.
std::string with_stand_ins(std::string_view given, std::vector<StandIn>& stand_ins) {
    std::string scratch;
    std::size_t cursor = 0;
    for (StandIn& stand_in : stand_ins) {
        // The blank line parts the comments, which clang-format would align.
        const std::string where =
            std::string(given.substr(stand_in.where.offset, stand_in.where.length)) + stand_in.trailing + "\n\n";
        scratch += given.substr(cursor, stand_in.declaration.offset - cursor);
        scratch.append(std::max<std::size_t>(stand_in.column, 4) - 3, 'x');
        scratch += " =";
        scratch += stand_in.line_break;
        stand_in.joined = scratch.size();
        scratch += where;
        scratch += kLineAbove;
        scratch += stand_in.line_break;
        stand_in.own_line = scratch.size();
        scratch += where;
        stand_in.end = scratch.size();
        cursor = stand_in.declaration.end();
    }
    scratch += given.substr(cursor);
    return scratch;
}

// Whether clang-format begins a line in `span` of `text` where none begins.
bool breaks_a_line(std::string_view text, source::ByteSpan span, const std::vector<FormatEdit>& edits) {
    return std::ranges::any_of(edits, [&](const FormatEdit& edit) {
        return span.offset <= edit.span.offset && edit.span.end() <= span.end() && edit.replacement.contains('\n') &&
               !text.substr(edit.span.offset, edit.span.length).contains('\n');
    });
}

} // namespace

PredicateLayout lay_out_predicates(const LayoutReading& reading, std::string_view text, std::string_view cpp_text,
                                   const std::vector<source::ByteSpan>& predicates, const std::string& clang_format,
                                   const std::string& style_config, const std::string& stem,
                                   std::vector<diagnostics::Diagnostic>& out) {
    const frontend::TokenStream& stream = reading.stream;
    const std::vector<source::ByteSpan>& comments = stream.comments();
    PredicateLayout layout;
    std::vector<StandIn> stand_ins = refinement_stand_ins(reading, text, layout.refinements);

    // A refinement's predicate that is not C++ is kept as written. To
    // clang-format it is a name as long.
    std::vector<source::ByteSpan> kept;
    std::vector<source::ByteSpan> cpp_predicates = predicates;
    for (const StandIn& stand_in : stand_ins) {
        const bool cpp = !has_cppl_only_syntax(text.substr(stand_in.predicate.offset, stand_in.predicate.length));
        (cpp ? cpp_predicates : kept).push_back(stand_in.predicate);
    }
    std::string given = operators_as_no_declarators(std::string(cpp_text), stream, cpp_predicates);
    std::string written(text);
    for (const StandIn& stand_in : stand_ins) {
        given.replace(stand_in.where.offset, kWhere.size(), kWhile);
        blank_line_breaks(given, stream, stand_in.where, kept);
        blank_line_breaks(written, stream, stand_in.where, kept);
    }
    for (const source::ByteSpan predicate : kept) {
        given.replace(predicate.offset, predicate.length, predicate.length, 'x');
    }

    const std::string scratch = with_stand_ins(given, stand_ins);
    const auto in_scratch = [&](std::size_t offset) {
        const auto next = std::ranges::upper_bound(stand_ins, offset, {},
                                                   [](const StandIn& stand_in) { return stand_in.declaration.offset; });
        return next == stand_ins.begin() ? offset
                                         : std::prev(next)->end + (offset - std::prev(next)->declaration.end());
    };
    std::vector<source::ByteSpan> asked;
    asked.reserve(predicates.size() + stand_ins.size());
    for (const source::ByteSpan predicate : predicates) {
        asked.push_back({in_scratch(predicate.offset), predicate.length});
    }
    for (const StandIn& stand_in : stand_ins) {
        const std::size_t begin = stand_in.joined - stand_in.line_break.size();
        asked.push_back({begin, stand_in.end - begin});
    }
    const std::vector<FormatEdit> edits =
        format_expression_spans(scratch, asked, clang_format, style_config, stem, out);

    // `span` of the document, which stands at `at` in the text given, laid out.
    // An edit that writes more than whitespace parts a literal or a comment
    // that is too long for its line, which stays whole.
    const std::vector<std::size_t> joints = operator_joints(stream);
    const auto laid_out = [&](std::size_t at, source::ByteSpan span) {
        std::vector<FormatEdit> within;
        for (const FormatEdit& edit : edits) {
            if (!spans_overlap(edit.span, {at, span.length}) || edit.span.offset < at) {
                continue;
            }
            FormatEdit moved{{edit.span.offset - at + span.offset, edit.span.length}, edit.replacement};
            if (keeps_every_byte(text, moved) && !splits_operator(moved, joints) && !inside_any(kept, moved.span)) {
                within.push_back(std::move(moved));
            }
        }
        return apply_expression_edits(written, span, within);
    };
    for (const source::ByteSpan predicate : predicates) {
        layout.clauses.emplace(predicate.offset, laid_out(in_scratch(predicate.offset), predicate));
    }
    for (const StandIn& stand_in : stand_ins) {
        const std::size_t indented = stand_in.line_break.size();
        const std::string above = apply_expression_edits(
            scratch, {stand_in.own_line - indented - kLineAbove.size(), kLineAbove.size() + indented}, edits);
        if (above.starts_with(kLineAbove)) {
            continue; // `// clang-format off`
        }
        const std::string line_break = above.substr(above.find('\n'));
        const bool fits = !ends_in_line_comment(text, comments, stand_in.where.offset) &&
                          on_one_line(written, comments, stand_in.where) &&
                          apply_expression_edits(scratch, {stand_in.joined - indented, indented}, edits) == " " &&
                          !breaks_a_line(scratch, {stand_in.joined, stand_in.where.length}, edits);
        RefinementTail& tail = layout.refinements[stand_in.tail];
        tail.text = gap_on_line(text, comments, tail.span.offset, stand_in.where.offset, line_break.size() - 1);
        tail.text.resize(tail.text.find_last_not_of(" \n") + 1);
        tail.text += fits ? " " : line_break;
        tail.text += laid_out(fits ? stand_in.joined : stand_in.own_line, stand_in.where);
    }
    return layout;
}

void add_tail(std::vector<CpplStatement>& statements, const RefinementTail& tail, std::string_view text) {
    const std::size_t line_break = text.rfind('\n');
    std::size_t width = text.size() - 1; // but for the space after the base type
    if (line_break != std::string_view::npos) {
        statements.push_back({{tail.span.offset, 1}, CpplStatement::Form::End});
        width -= std::min(width, line_break + tail.column);
    }
    width = std::clamp<std::size_t>(width, 1, tail.span.length - 1);
    statements.push_back({{tail.span.end() - width, width}, CpplStatement::Form::Word});
}

} // namespace cppl::formatter::detail
