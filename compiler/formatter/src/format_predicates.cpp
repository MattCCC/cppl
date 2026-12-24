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

// Between two premises clang-format reads the `<` of one and the `>` of another
// as angle brackets, `a<b, c> d`. A `<` that its own proposition does not close
// compares, and `given` holds a `>` in its place, which is spaced and binds as
// it does and opens nothing. The `>` of a connective is one of `joints`, and
// closes nothing (`operator_joints`).
void hide_comparisons(std::string& given, const frontend::TokenStream& stream, const std::vector<std::size_t>& joints,
                      const std::vector<source::ByteSpan>& propositions) {
    for (const source::ByteSpan proposition : propositions) {
        std::vector<std::size_t> open;
        std::size_t depth = 0;
        for (auto token = token_at(stream, proposition.offset); token->span.offset < proposition.end(); ++token) {
            if (token->is_punctuator("(") || token->is_punctuator("[") || token->is_punctuator("{")) {
                ++depth;
            } else if (token->is_punctuator(")") || token->is_punctuator("]") || token->is_punctuator("}")) {
                --depth;
            } else if (depth == 0 && token->is_punctuator("<")) {
                open.push_back(token->span.offset);
            } else if (depth == 0 && (token->is_punctuator(">") || token->is_punctuator(">>")) &&
                       !std::ranges::binary_search(joints, token->span.offset)) {
                open.resize(open.size() - std::min(open.size(), token->span.length));
            }
        }
        for (const std::size_t less : open) {
            given[less] = '>';
        }
    }
}

// `clause`, one of whose propositions clang-format cannot lay out, with each as
// `lay_out` gives it and the names and commas between them spaced as in C++:
// `h : P, k : Q`. A comment or a line break between two of them stays, with the
// whitespace around it.
template <typename LayOut>
std::string space_premises(const frontend::TokenStream& stream, std::string_view text, const frontend::Clause& clause,
                           const LayOut& lay_out) {
    std::string spaced;
    std::size_t cursor = clause.expression.offset;
    std::string_view before;
    const auto add = [&](source::ByteSpan word, std::string_view spelling, std::string_view laid_out) {
        const std::string_view gap = text.substr(cursor, word.offset - cursor);
        if (gap.find_first_not_of(" \t") != std::string_view::npos) {
            spaced += gap;
        } else if (before == "," || before == ":" || spelling == ":") {
            spaced += ' ';
        }
        spaced += laid_out;
        cursor = word.end();
        before = spelling;
    };
    const auto add_words_up_to = [&](std::size_t offset) {
        for (auto word = token_at(stream, cursor); word->span.offset < offset; ++word) {
            add(word->span, word->text, text.substr(word->span.offset, word->span.length));
        }
    };
    for (const source::ByteSpan proposition : propositions_of(stream, clause)) {
        add_words_up_to(proposition.offset);
        add(proposition, {}, lay_out(proposition));
    }
    add_words_up_to(clause.expression.end());
    add({clause.expression.end(), 0}, {}, {});
    return spaced;
}

// Blanks in `text` the line breaks between two tokens of `span`, but for those
// in `kept`: where a predicate breaks is clang-format's to say. One beside a
// comment stays, as it does in a C++ expression.
void blank_line_breaks(std::string& text, const frontend::TokenStream& stream, source::ByteSpan span,
                       const std::vector<source::ByteSpan>& kept) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    for (auto token = token_at(stream, span.offset); token != tokens.end() && std::next(token) != tokens.end();
         ++token) {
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
                                   const std::vector<const frontend::Clause*>& clauses, const std::string& clang_format,
                                   const std::string& style_config, const std::string& stem,
                                   std::vector<diagnostics::Diagnostic>& out) {
    const frontend::TokenStream& stream = reading.stream;
    const std::vector<source::ByteSpan>& comments = stream.comments();
    PredicateLayout layout;
    std::vector<StandIn> stand_ins = refinement_stand_ins(reading, text, layout.refinements);

    // A proposition that is not C++ is kept as written, from its first word to
    // its last. To clang-format it is a name as long.
    const auto is_cpp = [&](source::ByteSpan span) {
        return !has_cppl_only_syntax(text.substr(span.offset, span.length));
    };
    std::vector<source::ByteSpan> kept;
    std::vector<source::ByteSpan> predicates; // the clauses, or what of them is C++
    std::vector<source::ByteSpan> premises;   // of the clauses with more than one
    for (const frontend::Clause* clause : clauses) {
        const std::vector<source::ByteSpan> propositions = propositions_of(stream, *clause);
        if (propositions.size() > 1) {
            premises.insert(premises.end(), propositions.begin(), propositions.end());
        }
        // Where no other premise stands beside it, nothing of its clause is
        // asked for, and it stays in the text given as it is.
        if (is_cpp(clause->expression)) {
            predicates.push_back(clause->expression);
        } else if (std::ranges::any_of(propositions, is_cpp)) {
            for (const source::ByteSpan proposition : propositions) {
                (is_cpp(proposition) ? predicates : kept).push_back(proposition);
            }
        }
    }
    std::vector<source::ByteSpan> cpp_predicates = predicates;
    for (const StandIn& stand_in : stand_ins) {
        if (is_cpp(stand_in.predicate)) {
            cpp_predicates.push_back(stand_in.predicate);
        } else {
            kept.push_back(words_of(stream, stand_in.predicate));
        }
    }
    const std::vector<std::size_t> joints = operator_joints(stream);
    std::string given = operators_as_no_declarators(std::string(cpp_text), stream, cpp_predicates);
    hide_comparisons(given, stream, joints, premises);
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
    // clang-format lays out the whole line of what it is asked for.
    const auto lay_out = [&](source::ByteSpan predicate) {
        return is_cpp(predicate) ? laid_out(in_scratch(predicate.offset), predicate)
                                 : std::string(text.substr(predicate.offset, predicate.length));
    };
    for (const frontend::Clause* clause : clauses) {
        layout.clauses.emplace(clause->expression.offset, is_cpp(clause->expression)
                                                              ? lay_out(clause->expression)
                                                              : space_premises(stream, text, *clause, lay_out));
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
