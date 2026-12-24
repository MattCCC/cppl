// The predicates of a unit, laid out by clang-format: those of clauses, each at
// the column its clause is written at, and those of refinements, for which it
// says too whether `where (P);` fits on the line of the base type, and how it
// reads on a line of its own (GRAMMAR.md 49).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <map>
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
    std::size_t tail = 0; // the refinement's place among the tails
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

// The first token at `offset` or after it.
std::vector<frontend::Token>::const_iterator token_at(const frontend::TokenStream& stream, std::size_t offset) {
    return std::ranges::lower_bound(stream.tokens(), offset, {},
                                    [](const frontend::Token& token) { return token.span.offset; });
}

// `span` from its first word to its last.
source::ByteSpan words_of(const frontend::TokenStream& stream, source::ByteSpan span) {
    const auto first = token_at(stream, span.offset);
    const auto past = token_at(stream, span.end());
    return first == past ? span
                         : source::ByteSpan{first->span.offset, std::prev(past)->span.end() - first->span.offset};
}

// The proposition of each premise of `clause`, after the name `h :` it may
// have (GRAMMAR.md 3.1). A comma parts two premises where it parts the
// components of a measure, outside brackets and template arguments.
std::vector<source::ByteSpan> propositions_of(const frontend::TokenStream& stream, const frontend::Clause& clause) {
    std::vector<source::ByteSpan> propositions;
    for (const frontend::MeasureComponent& premise : frontend::measure_components(stream, clause)) {
        source::ByteSpan proposition = premise.expression;
        const auto name = token_at(stream, proposition.offset);
        if (name->is(frontend::TokenKind::Identifier) && std::next(name)->is_punctuator(":") &&
            std::next(name, 2)->span.offset < proposition.end()) {
            const std::size_t begin = std::next(name, 2)->span.offset;
            proposition = {begin, proposition.end() - begin};
        }
        if (proposition.length != 0) {
            propositions.push_back(proposition);
        }
    }
    return propositions;
}

// clang-format reads the `<` of one comparison and the `>` of another as angle
// brackets past a comma and past a connective, `a<b, c> d` and `a<b ==> c>(d)`.
// A `<` compares that is not closed where its proposition ends or a connective,
// told by `joints` (`operator_joints`), begins, and `given` holds a `>` in its
// place, which is spaced and binds as it does and opens nothing.
void hide_comparisons(std::string& given, const frontend::TokenStream& stream, const std::vector<std::size_t>& joints,
                      source::ByteSpan proposition) {
    std::map<std::ptrdiff_t, std::vector<std::size_t>> open; // the `<` not closed, by the brackets around them
    std::ptrdiff_t depth = 0;
    const auto hide = [&] {
        for (const std::size_t less : open[depth]) {
            given[less] = '>';
        }
        open[depth].clear();
    };
    for (auto token = token_at(stream, proposition.offset); token->span.offset < proposition.end(); ++token) {
        if (token->is_punctuator("(") || token->is_punctuator("[") || token->is_punctuator("{")) {
            ++depth;
        } else if (token->is_punctuator(")") || token->is_punctuator("]") || token->is_punctuator("}")) {
            --depth;
        } else if (token->is_punctuator("<")) {
            open[depth].push_back(token->span.offset);
        } else if (std::ranges::binary_search(joints, token->span.end())) {
            hide();
        } else if (token->is_punctuator(">") || token->is_punctuator(">>")) {
            std::vector<std::size_t>& closed = open[depth];
            closed.resize(closed.size() - std::min(closed.size(), token->span.length));
        }
    }
    hide();
}

// A premise that holds a quantifier is no C++ and is kept as written, from its
// first word to its last. This writes a raw string literal over it, as long and
// with the same line breaks: clang-format lays out what stands beside it by
// where it begins and ends, and changes nothing in it.
void write_literal(std::string& given, source::ByteSpan proposition) {
    constexpr std::string_view kOpen = "R\"(";
    constexpr std::string_view kClose = ")\"";
    std::replace_if(
        given.begin() + static_cast<std::ptrdiff_t>(proposition.offset),
        given.begin() + static_cast<std::ptrdiff_t>(proposition.end()), [](char byte) { return byte != '\n'; }, 'x');
    given.replace(proposition.offset, kOpen.size(), kOpen);
    given.replace(proposition.end() - kClose.size(), kClose.size(), kClose);
}

// Blanks in `text` the line breaks between two tokens of `span`, but for those
// inside one of `kept`: where a predicate breaks is clang-format's to say. One
// beside a comment stays, as it does in a C++ expression.
void blank_line_breaks(std::string& text, const frontend::TokenStream& stream, source::ByteSpan span,
                       const std::vector<source::ByteSpan>& kept) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    for (auto token = token_at(stream, span.offset); token != tokens.end() && std::next(token) != tokens.end();
         ++token) {
        const source::ByteSpan gap{token->span.end(), std::next(token)->span.offset - token->span.end()};
        if (gap.end() >= span.end()) {
            break;
        }
        if (stream.spelling(gap).find_first_not_of(" \t\r\n") == std::string_view::npos &&
            std::ranges::none_of(kept, [gap](source::ByteSpan proposition) {
                return proposition.offset <= gap.offset && gap.end() <= proposition.end();
            })) {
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

// `span` of `text` with those of `edits` that clang-format makes in it, where it
// stands at `at` of the text given. One that writes more than whitespace parts
// a literal or a comment that is too long for its line, which stays whole. No
// line is broken between a '(' and one of `kept`: that makes it no shorter.
std::string laid_out(std::string_view text, source::ByteSpan span, const std::vector<FormatEdit>& edits, std::size_t at,
                     const std::vector<std::size_t>& joints, const std::vector<source::ByteSpan>& kept) {
    std::vector<FormatEdit> within;
    for (const FormatEdit& edit : edits) {
        if (edit.span.offset < at || at + span.length < edit.span.end()) {
            continue;
        }
        FormatEdit moved{{edit.span.offset - at + span.offset, edit.span.length}, edit.replacement};
        if (moved.replacement.contains('\n') && text.substr(0, moved.span.offset).ends_with('(') &&
            std::ranges::binary_search(kept, moved.span.end(), {}, &source::ByteSpan::offset)) {
            moved.replacement.clear();
        }
        if (keeps_every_byte(text, moved) && !splits_operator(moved, joints)) {
            within.push_back(std::move(moved));
        }
    }
    return apply_expression_edits(text, span, within);
}

// What stands for the text that shares the line behind the ')' of a
// declaration's last clause: a ';', or ` = 0;` and the like, as wide but without
// the '=', behind which clang-format would rather break the line.
std::string behind_the_clauses(const frontend::TokenStream& stream, const frontend::Clause& clause) {
    const auto next = token_at(stream, clause.expression.end() + 1);
    if (next->is_punctuator("=")) {
        return std::string(std::string_view(" = ").size() + std::next(next)->text.size(), '#') + ';';
    }
    return next->is_punctuator(";") ? ";" : "";
}

} // namespace

std::vector<RefinementTail> lay_out_refinements(const LayoutReading& reading, std::string_view text,
                                                std::string_view cpp_text, const std::string& clang_format,
                                                const std::string& style_config, const std::string& stem,
                                                std::vector<diagnostics::Diagnostic>& out) {
    const frontend::TokenStream& stream = reading.stream;
    const std::vector<source::ByteSpan>& comments = stream.comments();
    std::vector<RefinementTail> tails;
    std::vector<StandIn> stand_ins = refinement_stand_ins(reading, text, tails);

    std::vector<source::ByteSpan> predicates;
    std::vector<source::ByteSpan> kept;
    for (const StandIn& stand_in : stand_ins) {
        predicates.push_back(stand_in.predicate);
        if (has_cppl_only_syntax(text.substr(stand_in.predicate.offset, stand_in.predicate.length))) {
            kept.push_back(words_of(stream, stand_in.predicate));
        }
    }
    std::string given = operators_as_no_declarators(std::string(cpp_text), stream, predicates);
    std::string written(text);
    const std::vector<std::size_t> joints = operator_joints(stream);
    for (const StandIn& stand_in : stand_ins) {
        hide_comparisons(given, stream, joints, stand_in.predicate);
        given.replace(stand_in.where.offset, kWhere.size(), kWhile);
        blank_line_breaks(given, stream, stand_in.where, kept);
        blank_line_breaks(written, stream, stand_in.where, kept);
    }
    // A predicate that holds a quantifier is no C++ and is kept as written, from
    // its first word to its last. To clang-format it is a name as long.
    for (const source::ByteSpan predicate : kept) {
        given.replace(predicate.offset, predicate.length, predicate.length, 'x');
    }

    const std::string scratch = with_stand_ins(given, stand_ins);
    std::vector<source::ByteSpan> asked;
    for (const StandIn& stand_in : stand_ins) {
        const std::size_t begin = stand_in.joined - stand_in.line_break.size();
        asked.push_back({begin, stand_in.end - begin});
    }
    const std::vector<FormatEdit> edits =
        format_expression_spans(scratch, asked, clang_format, style_config, stem, out);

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
        RefinementTail& tail = tails[stand_in.tail];
        tail.text = gap_on_line(text, comments, tail.span.offset, stand_in.where.offset, line_break.size() - 1);
        tail.text.resize(tail.text.find_last_not_of(" \n") + 1);
        tail.text += fits ? " " : line_break;
        tail.text += laid_out(written, stand_in.where, edits, fits ? stand_in.joined : stand_in.own_line, joints, kept);
    }
    return tails;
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

// The text clang-format is given holds the predicates alone, so nothing around
// a clause changes how its predicate reads. Each stands there twice, in the
// parentheses of an `if`, which hold an expression, and in those of a `typeof`,
// which do too: clang-format breaks the line behind the first '(' where a word
// is too long for it, and never behind the second. Blocks bring both to the
// column of the clause and `~`s their '(' to the column it has there. The '('
// is given at the column it is written at, since clang-format breaks the lines
// beside a comment over several of them by where these stand below each other.
// The '}' ends its line, on which only what stands behind the clauses takes
// room.
//
//     {{
//     ~~~~~if
//                (P)}}
//     {{
//     ~~typeof
//                (P)}}
//
PredicateText lay_out_clauses(const LayoutReading& reading, std::string_view text, std::string_view cpp_text,
                              std::vector<PlacedClause> clauses, const std::string& clang_format,
                              const std::string& style_config, const std::string& stem,
                              std::vector<diagnostics::Diagnostic>& out) {
    const frontend::TokenStream& stream = reading.stream;
    const std::vector<source::ByteSpan>& comments = stream.comments();
    const std::vector<std::size_t> joints = operator_joints(stream);
    std::ranges::sort(clauses, {}, [](const PlacedClause& placed) { return placed.clause->keyword.offset; });

    std::vector<source::ByteSpan> predicates;
    predicates.reserve(clauses.size());
    for (const PlacedClause& placed : clauses) {
        predicates.push_back(placed.clause->expression);
    }
    std::string given = operators_as_no_declarators(std::string(cpp_text), stream, predicates);

    std::string scratch;
    std::vector<source::ByteSpan> asked;
    auto comment = comments.begin();
    for (const PlacedClause& placed : clauses) {
        const frontend::Clause& clause = *placed.clause;
        const source::ByteSpan predicate = clause.expression;
        for (const source::ByteSpan proposition : propositions_of(stream, clause)) {
            hide_comparisons(given, stream, joints, proposition);
            if (has_cppl_only_syntax(text.substr(proposition.offset, proposition.length))) {
                write_literal(given, proposition);
            }
        }

        // `// clang-format off` holds for what follows it here too.
        for (; comment != comments.end() && comment->offset < predicate.offset; ++comment) {
            const std::string_view written = text.substr(comment->offset, comment->length);
            if (written.contains("clang-format")) {
                scratch += written;
                scratch += '\n';
            }
        }
        while (comment != comments.end() && comment->offset < predicate.end()) {
            ++comment;
        }

        const std::size_t blocks = placed.column / kIndentWidth;
        const std::size_t column =
            end_column(canonical_clause_head(text, comments, clause, placed.column), placed.column);
        for (const std::string_view word : {"if ", "typeof"}) {
            const std::size_t taken = blocks * kIndentWidth + word.size();
            scratch.append(blocks, '{');
            scratch += '\n';
            scratch.append(std::max(column, taken) - taken, '~');
            scratch += word;
            scratch += '\n';
            scratch.append(line_start_column(text, predicate.offset - 1), ' ');
            scratch += '(';
            asked.push_back({scratch.size(), predicate.length});
            scratch += given.substr(predicate.offset, predicate.length);
            scratch += ')';
            scratch += behind_the_clauses(stream, clause);
            scratch.append(blocks, '}');
            scratch += '\n';
        }
    }
    const std::vector<FormatEdit> edits =
        format_expression_spans(scratch, asked, clang_format, style_config, stem, out);

    PredicateText laid_out_predicates;
    for (std::size_t index = 0; index < predicates.size(); ++index) {
        std::string predicate = laid_out(text, predicates[index], edits, asked[2 * index].offset, joints, {});
        if (predicate.substr(0, predicate.find_first_not_of(" \t\r\n")).contains('\n')) {
            predicate = laid_out(text, predicates[index], edits, asked[2 * index + 1].offset, joints, {});
        }
        laid_out_predicates.emplace(predicates[index].offset, std::move(predicate));
    }
    return laid_out_predicates;
}

} // namespace cppl::formatter::detail
