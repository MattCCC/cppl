#include "cppl/formatter/format.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <iterator>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::formatter {

using detail::apply_expression_edits;
using detail::ArmRegion;
using detail::binds_value;
using detail::canonical_let_header;
using detail::canonical_statement_header;
using detail::ClauseRegion;
using detail::collect_arm_regions;
using detail::collect_block_statements;
using detail::collect_proof_regions;
using detail::collect_regions;
using detail::comes_before;
using detail::CpplStatement;
using detail::declaration_start;
using detail::directive_spells_cppl;
using detail::format_expression_spans;
using detail::gap_begin;
using detail::gap_on_line;
using detail::has_cppl_only_syntax;
using detail::keeps_every_byte;
using detail::keyword_spelling;
using detail::kIndentWidth;
using detail::lay_out_cpp;
using detail::layout_depth_at;
using detail::line_number;
using detail::line_start_column;
using detail::LineEndings;
using detail::make_arm_edit;
using detail::make_clause_edit;
using detail::make_proves_edit;
using detail::nested_block;
using detail::operator_joints;
using detail::operators_as_no_declarators;
using detail::predicate_text;
using detail::PredicateText;
using detail::ProofRegion;
using detail::read_for_layout;
using detail::requested_cpp_edits;
using detail::spans_overlap;
using detail::splits_operator;
using detail::template_header_break;
using detail::touches_as_written;
using detail::type_braces_as_parentheses;
using detail::widen_over_whitespace;

namespace {

// One pass: relocate every C++L clause overlapping `ranges` and hand every
// other touched line to clang-format. A single pass is not always already at
// its fixed point (see `format_ranges` below), so this is internal.
FormatResult format_ranges_once(const FormatRequest& request, const std::vector<source::ByteSpan>& ranges) {
    FormatResult result;

    const detail::LayoutReading reading =
        read_for_layout(request.text, request.virtual_path.empty() ? "buffer.cpp" : request.virtual_path);
    const frontend::TokenStream& stream = reading.stream;
    const frontend::Syntax& syntax = reading.syntax;

    std::vector<ClauseRegion> all_regions = collect_regions(stream, syntax);
    // A template header breaks before the declaration's first byte, before
    // any macro leading it.
    for (ClauseRegion& region : all_regions) {
        region.declaration_offset = declaration_start(reading, region.declaration_offset);
    }
    const std::vector<ProofRegion> all_proof_regions = collect_proof_regions(stream, syntax);
    std::vector<ArmRegion> all_arm_regions;
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        collect_arm_regions(proof.statements, all_arm_regions);
    }
    // A case split on a runtime path lays its arms out as one in a proof body
    // does (GRAMMAR.md 49).
    for (const frontend::PathCaseSplit& split : syntax.path_splits) {
        if (split.statement.arms_span.length != 0) {
            all_arm_regions.push_back(ArmRegion{&split.statement});
        }
    }
    // A binding of a right-hand side at the top of a proof. One inside a nested
    // block is laid out with that block (`make_arm_edit`).
    std::vector<const frontend::ProofStatement*> bindings;
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        for (const frontend::ProofStatement& statement : proof.statements) {
            if (binds_value(statement)) {
                bindings.push_back(&statement);
            }
        }
    }

    const bool whole_document = ranges.empty();
    // A zero-length range is a cursor position, not an empty interval: it
    // selects whatever region it sits inside, including right at that
    // region's own first byte (`spans_overlap`'s half-open `<`/`<` test
    // never holds for two spans of total length zero at the same offset, so
    // it is checked here as inclusive point-containment instead - the same
    // "smallest safe unit containing a position" contract `format_on_type`
    // already documents).
    auto overlaps_request = [&](source::ByteSpan span) {
        if (whole_document) {
            return true;
        }
        return std::ranges::any_of(ranges, [&](source::ByteSpan range) {
            if (range.length == 0) {
                return range.offset >= span.offset && range.offset <= span.end();
            }
            return spans_overlap(range, span);
        });
    };

    const std::filesystem::path virtual_path(request.virtual_path);
    std::string stem = virtual_path.filename().string();
    if (stem.empty()) {
        stem = "buffer.cpp";
    }
    const std::string& style_config = request.style_config;

    // Every predicate this pass may relocate, reformatted through Clang in one
    // batched call (AGENTS.md 14: never reimplement C++ expression spacing).
    // Collected up front so `canonical_clause_block`/`canonical_proves_block`/
    // the `where` replacement below can all read back already-canonical
    // predicate text instead of copying source bytes verbatim.
    // A predicate spelling C++L-only syntax is withheld from the batch: see
    // `has_cppl_only_syntax`. `predicate_text` then falls back to its source
    // bytes, which is the canonical form for those constructs.
    std::vector<source::ByteSpan> predicate_spans;
    predicate_spans.reserve(syntax.refinement_types.size());
    const auto collect = [&](source::ByteSpan span) {
        if (!has_cppl_only_syntax(request.text.substr(span.offset, span.length))) {
            predicate_spans.push_back(span);
        }
    };
    for (const auto& refinement : syntax.refinement_types) {
        collect(refinement.predicate);
    }
    for (const ClauseRegion& region : all_regions) {
        for (const frontend::Clause* clause : region.clauses) {
            collect(clause->expression);
        }
    }
    for (const ProofRegion& region : all_proof_regions) {
        collect(region.proves.expression);
    }

    // clang-format reads a C++L connective as the C++ tokens it is written
    // with and would space them apart; no edit of its may touch one.
    const std::vector<std::size_t> joints = operator_joints(stream);
    const std::string cpp_text = type_braces_as_parentheses(request.text, stream);
    PredicateText reformatted_predicates;
    if (!predicate_spans.empty()) {
        std::vector<diagnostics::Diagnostic> predicate_diagnostics;
        std::vector<FormatEdit> predicate_edits =
            format_expression_spans(operators_as_no_declarators(cpp_text, stream, predicate_spans), predicate_spans,
                                    request.clang_format, style_config, stem, predicate_diagnostics);
        std::erase_if(predicate_edits, [&](const FormatEdit& edit) { return splits_operator(edit, joints); });
        result.diagnostics.insert(result.diagnostics.end(), predicate_diagnostics.begin(), predicate_diagnostics.end());
        for (source::ByteSpan span : predicate_spans) {
            std::vector<FormatEdit> within;
            std::ranges::copy_if(predicate_edits, std::back_inserter(within),
                                 [&](const FormatEdit& edit) { return spans_overlap(edit.span, span); });
            reformatted_predicates.emplace(span.offset, apply_expression_edits(request.text, span, within));
        }
    }

    std::vector<FormatEdit> edits;
    // What this layer lays out, whether the request reaches it or not, and what
    // stays as written: clang-format lays out the C++ around it (`lay_out_cpp`).
    std::vector<source::ByteSpan> cppl_spans;

    // `where` is part of the refinement declaration, not a continuation
    // clause. Mask its predicate from clang-format just as other clauses are
    // masked; C++ function-call spacing must not change specification spacing.
    for (const auto& refinement : syntax.refinement_types) {
        const auto where = std::ranges::find_if(stream.tokens(), [&](const auto& token) {
            return token.is_identifier("where") && token.span.offset >= refinement.base.end() &&
                   token.span.end() < refinement.predicate.offset;
        });
        if (where == stream.tokens().end())
            continue;
        const source::ByteSpan span{where->span.offset, refinement.predicate.end() + 1 - where->span.offset};
        cppl_spans.push_back(span);
        std::string replacement = "where";
        replacement += gap_on_line(request.text, stream.comments(), where->span.end(), refinement.predicate.offset - 1,
                                   (layout_depth_at(stream, where->span.offset) + 1) * kIndentWidth);
        replacement += '(';
        replacement += predicate_text(request.text, refinement.predicate, reformatted_predicates);
        replacement += ')';
        if (overlaps_request(span) && stream.spelling(span) != replacement)
            edits.push_back({span, std::move(replacement)});
    }

    for (const ClauseRegion& region : all_regions) {
        if (const std::optional<source::ByteSpan> header_break =
                template_header_break(request.text, region.declaration_offset);
            header_break.has_value()) {
            cppl_spans.push_back(*header_break);
            if (overlaps_request(*header_break) &&
                request.text.substr(header_break->offset, header_break->length) != "\n")
                edits.push_back({*header_break, "\n"});
        }
        cppl_spans.push_back(widen_over_whitespace(request.text, region.span));
    }
    for (const ProofRegion& region : all_proof_regions) {
        cppl_spans.push_back(widen_over_whitespace(request.text, region.span));
    }
    // A statement is withheld from its keyword on, a binding of a right-hand
    // side up to its `=`: the header may stand on the lines above the '{'. The
    // line breaks and the indentation before the keyword are clang-format's.
    std::vector<CpplStatement> statements;
    for (const ArmRegion& region : all_arm_regions) {
        const std::size_t keyword = region.statement->keyword.offset;
        statements.push_back({{keyword, nested_block(*region.statement).end() - keyword}});
    }
    for (const frontend::ProofStatement* binding : bindings) {
        const std::size_t keyword = binding->keyword.offset;
        const std::size_t end = gap_begin(request.text, stream.comments(), binding->value.offset);
        statements.push_back({{keyword, end - keyword}, CpplStatement::Form::Assignment});
    }
    for (const CpplStatement& statement : statements) {
        cppl_spans.push_back(statement.span);
    }
    for (const ArmRegion& region : all_arm_regions) {
        collect_block_statements(request.text, stream.comments(), *region.statement, statements);
    }
    // The proposition `assume` or `let` states is C++L syntax (`==>`,
    // `forall (T x) { P }`) that clang-format would respace as C++, so it is
    // withheld byte for byte; the statement's line is still indented.
    const auto withhold_propositions = [&](auto&& self,
                                           const std::vector<frontend::ProofStatement>& statements) -> void {
        for (const frontend::ProofStatement& statement : statements) {
            if ((statement.kind == frontend::ProofStatementKind::Assume ||
                 statement.kind == frontend::ProofStatementKind::Let) &&
                statement.proposition.length != 0) {
                cppl_spans.push_back(statement.proposition);
            }
            for (const frontend::ProofArm& arm : statement.arms) {
                self(self, arm.statements);
            }
            self(self, statement.body);
        }
    };
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        withhold_propositions(withhold_propositions, proof.statements);
    }

    // clang-format lays a macro's body out as C++, parting C++L's implication
    // `==>` into `==` and `>` and respacing a quantifier or a clause as a
    // call, which changes what a clause invoking the macro states
    // or how a clause it holds is written. A directive spelling C++L is left
    // exactly as written, every byte of it.
    for (const frontend::Directive& directive : stream.directives()) {
        if (directive_spells_cppl(request.text.substr(directive.span.offset, directive.span.length))) {
            cppl_spans.push_back(directive.span);
        }
    }

    // A declaration led by a macro whose expansion the formatter cannot see
    // may not be C++L where it seems to be, or stand at another depth, so it
    // is neither laid out as C++L nor reflowed as C++: every byte of it stays.
    cppl_spans.insert(cppl_spans.end(), reading.as_written.begin(), reading.as_written.end());
    std::erase_if(statements,
                  [&](const CpplStatement& statement) { return touches_as_written(reading, statement.span); });

    // A loop and a statement of C++L stand among the statements of a C++ body,
    // so clang-format says where their lines begin.
    std::map<std::size_t, std::size_t> columns;
    for (const ClauseRegion& region : all_regions) {
        if (region.loop) {
            columns.emplace(*region.loop, 0);
        }
    }
    for (const CpplStatement& statement : statements) {
        columns.emplace(statement.span.offset, 0);
    }
    std::optional<std::vector<FormatEdit>> cpp_edits =
        lay_out_cpp(cpp_text, stream.comments(), cppl_spans, statements, columns, request.clang_format, style_config,
                    stem, result.diagnostics);
    if (!cpp_edits) {
        return result;
    }
    std::erase_if(*cpp_edits, [&](const FormatEdit& edit) { return splits_operator(edit, joints); });

    for (ClauseRegion& region : all_regions) {
        if (!overlaps_request(region.span)) {
            continue;
        }
        if (region.loop) {
            region.declaration_column = columns[*region.loop];
        }
        if (std::optional<FormatEdit> edit =
                make_clause_edit(request.text, stream.comments(), region, reformatted_predicates);
            edit.has_value()) {
            edits.push_back(std::move(*edit));
        }
    }
    for (const ProofRegion& region : all_proof_regions) {
        if (!overlaps_request(region.span)) {
            continue;
        }
        if (std::optional<FormatEdit> edit =
                make_proves_edit(request.text, stream.comments(), region, reformatted_predicates);
            edit.has_value()) {
            edits.push_back(std::move(*edit));
        }
    }
    // The header of a statement, from its keyword: `cases f {`, `let h : P = {`
    // or, up to the right-hand side, `let h : P =`.
    const auto lay_out_header = [&](source::ByteSpan header, std::string replacement) {
        if (stream.spelling(header) != replacement) {
            edits.push_back({header, std::move(replacement)});
        }
    };
    std::vector<CpplStatement> laid_out;
    for (ArmRegion& region : all_arm_regions) {
        const frontend::ProofStatement& statement = *region.statement;
        const source::ByteSpan block = nested_block(statement);
        const std::size_t keyword = statement.keyword.offset;
        // The statement is laid out when the request reaches its block or the
        // lines of its header, which stand above the block where the '{' is
        // written below the subject.
        const std::size_t header_start = keyword - line_start_column(request.text, keyword);
        if (!overlaps_request(block) && !overlaps_request({header_start, block.offset - header_start})) {
            continue;
        }
        laid_out.push_back({{keyword, block.end() - keyword}});
        region.declaration_column = columns[keyword];
        if (overlaps_request(block)) {
            if (std::optional<FormatEdit> edit = make_arm_edit(request.text, stream.comments(), region, *cpp_edits);
                edit.has_value()) {
                edits.push_back(std::move(*edit));
            }
        }
        lay_out_header(
            {keyword, block.offset - keyword},
            canonical_statement_header(request.text, stream.comments(), statement, region.declaration_column));
    }
    for (const frontend::ProofStatement* binding : bindings) {
        const std::size_t keyword = binding->keyword.offset;
        const source::ByteSpan header{keyword,
                                      gap_begin(request.text, stream.comments(), binding->value.offset) - keyword};
        if (overlaps_request(header)) {
            laid_out.push_back({header, CpplStatement::Form::Assignment});
            lay_out_header(header, canonical_let_header(request.text, stream.comments(), *binding, columns[keyword]));
        }
    }

    // The line ranges to ask clang-format to look at: the requested range(s),
    // or the whole document. This deliberately does NOT carve out the lines a
    // C++L clause above already claimed: clang-format is allowed to have an
    // opinion about a boundary a clause touches (e.g. the space between a
    // proof's closing ')' and its body's '{' on the same physical line,
    // 'proves (p) { refl; }' - verified directly, clang-format wants to expand
    // that inline body under this repo's own AllowShortBlocksOnASingleLine:
    // Never, regardless of the clause sharing its line). Excluding the whole
    // line here would silently hide that legitimate ordinary-C++ edit; the
    // exact byte-overlap filter in `requested_cpp_edits` is what
    // actually protects clause text, at byte granularity instead of line
    // granularity, so this can safely stay permissive.
    std::vector<std::pair<std::size_t, std::size_t>> line_ranges;
    const std::size_t total_lines = line_number(request.text, request.text.size());
    if (whole_document) {
        line_ranges.emplace_back(1, total_lines);
    } else {
        for (source::ByteSpan range : ranges) {
            const std::size_t first = line_number(request.text, range.offset);
            const std::size_t last =
                line_number(request.text, range.end() == range.offset ? range.offset : range.end() - 1);
            line_ranges.emplace_back(first, last);
        }
    }

    // A C++L construct laid out anew would drop or move a directive written
    // inside it, or join it to another line, and so change the program; such
    // a construct is left exactly as written. A directive owns the line breaks
    // around it as well as its own text.
    std::erase_if(edits, [&](const FormatEdit& edit) {
        return std::ranges::any_of(stream.directives(), [&](const frontend::Directive& directive) {
            const std::size_t begin = directive.span.offset > 0 ? directive.span.offset - 1 : 0;
            const std::size_t end = std::min(directive.span.end() + 1, request.text.size());
            return spans_overlap(edit.span, source::ByteSpan{begin, end - begin});
        });
    });

    // This layer writes a construct out anew from the parts it knows. Where the
    // source holds anything else between them, the construct is left as written
    // rather than laid out without it.
    std::erase_if(edits, [&](const FormatEdit& edit) { return !keeps_every_byte(request.text, edit); });

    std::erase_if(edits, [&](const FormatEdit& edit) { return touches_as_written(reading, edit.span); });

    std::vector<FormatEdit> ordinary_edits =
        requested_cpp_edits(request.text, std::move(*cpp_edits), line_ranges, cppl_spans, laid_out);
    edits.insert(edits.end(), std::make_move_iterator(ordinary_edits.begin()),
                 std::make_move_iterator(ordinary_edits.end()));

    std::ranges::sort(edits, comes_before);

    result.ok = std::ranges::none_of(
        result.diagnostics, [](const auto& diagnostic) { return diagnostic.severity == diagnostics::Severity::Error; });
    result.edits = std::move(edits);
    return result;
}

} // namespace

namespace {

// How many passes a whole document is formatted in at most.
constexpr int kMaxDocumentPasses = 4;

std::string with_edits(std::string text, const std::vector<FormatEdit>& edits) {
    for (const FormatEdit& edit : std::views::reverse(edits)) {
        text.replace(edit.span.offset, edit.span.length, edit.replacement);
    }
    return text;
}

// A pass decides where clang-format breaks a line from the layout it was
// given, and its own edits can change that layout: a constructor's
// mem-initializers joined onto its last clause's line are broken where the
// clause block's old width was measured, and a second pass joins them again.
// A whole document is therefore formatted again from its own output until a
// pass changes nothing, a bounded number of times, and the change is one edit
// over the bytes that differ, so formatting the result changes nothing. A
// range is formatted in one pass: its offsets name the text as it was.
FormatResult format_until_settled(const FormatRequest& request, const std::vector<source::ByteSpan>& ranges) {
    FormatResult first = format_ranges_once(request, ranges);
    if (!ranges.empty() || !first.ok || first.edits.empty()) {
        return first;
    }
    std::string current = with_edits(request.text, first.edits);
    bool repeated = false;
    for (int pass = 1; pass < kMaxDocumentPasses; ++pass) {
        FormatRequest next = request;
        next.text = current;
        const FormatResult again = format_ranges_once(next, {});
        if (!again.ok || again.edits.empty()) {
            break;
        }
        current = with_edits(std::move(current), again.edits);
        repeated = true;
    }
    if (!repeated) {
        return first;
    }
    const std::string_view before = request.text;
    const std::string_view after = current;
    std::size_t prefix = 0;
    while (prefix < before.size() && prefix < after.size() && before[prefix] == after[prefix]) {
        ++prefix;
    }
    std::size_t suffix = 0;
    while (suffix < before.size() - prefix && suffix < after.size() - prefix &&
           before[before.size() - 1 - suffix] == after[after.size() - 1 - suffix]) {
        ++suffix;
    }
    first.edits = {FormatEdit{source::ByteSpan{prefix, before.size() - prefix - suffix},
                              std::string(after.substr(prefix, after.size() - prefix - suffix))}};
    return first;
}

// `request` for the text `endings` reads its document as.
FormatRequest with_text_of(const LineEndings& endings, const FormatRequest& request) {
    return {.text = endings.text(),
            .clang_format = request.clang_format,
            .style_config = request.style_config,
            .virtual_path = request.virtual_path};
}

} // namespace

FormatResult format_ranges(const FormatRequest& request, const std::vector<source::ByteSpan>& ranges) {
    const LineEndings endings(request.text);
    std::vector<source::ByteSpan> requested;
    requested.reserve(ranges.size());
    for (const source::ByteSpan range : ranges) {
        requested.push_back(endings.in_text(range));
    }
    FormatResult result = format_until_settled(with_text_of(endings, request), requested);
    result.edits = endings.in_document(std::move(result.edits), requested);
    return result;
}

FormatResult format_document(const FormatRequest& request) {
    return format_ranges(request, {});
}

namespace {

// Whether `trigger_character` is one this engine treats as "a syntactic unit
// was just completed," the only case worth reformatting a whole enclosing
// C++L clause for. An ordinary letter/digit typed mid-token (an editor may
// call `format_on_type` on every keystroke) is not such a signal: relocating
// the entire clause on every letter would repeatedly rewrite text around the
// cursor the developer has not finished typing, contradicting "never
// reformats more than what was just typed" for a unit far larger than one
// keystroke. This mirrors real LSP clients, which likewise register only a
// curated set of trigger characters for on-type formatting, never arbitrary
// identifier characters.
bool completes_a_syntactic_unit(const std::string& trigger_character) {
    return trigger_character == ")" || trigger_character == ";" || trigger_character == "}" ||
           trigger_character == "\n" || trigger_character == "\r";
}

// The unit to format once `trigger_character` was typed before `position`, if
// any.
std::optional<source::ByteSpan> typed_unit(const FormatRequest& request, std::size_t position,
                                           const std::string& trigger_character) {
    const detail::LayoutReading reading =
        read_for_layout(request.text, request.virtual_path.empty() ? "buffer.cpp" : request.virtual_path);
    const frontend::TokenStream& stream = reading.stream;
    const frontend::Syntax& syntax = reading.syntax;

    // A non-structural keystroke inside a clause is not a signal to relocate
    // it, and the enclosing-line fallback below would still reach the clause on
    // this line regardless of how narrowly it is scoped (the two share a line),
    // so this engine makes no edit rather than reaching outside the clause it
    // has no reason to touch yet.
    const bool structural_trigger = completes_a_syntactic_unit(trigger_character);
    for (const ClauseRegion& region : collect_regions(stream, syntax)) {
        if (position >= region.span.offset && position <= region.span.end()) {
            return structural_trigger ? std::optional(region.span) : std::nullopt;
        }
    }
    for (const ProofRegion& region : collect_proof_regions(stream, syntax)) {
        if (position >= region.span.offset && position <= region.span.end()) {
            return structural_trigger ? std::optional(region.span) : std::nullopt;
        }
    }

    // Not inside a recognized C++L clause: format only the enclosing line,
    // conservatively, rather than guessing at a larger ordinary-C++ unit.
    const std::size_t line_start = request.text.rfind('\n', position == 0 ? 0 : position - 1);
    const std::size_t start = (line_start == std::string_view::npos) ? 0 : line_start + 1;
    std::size_t end = request.text.find('\n', position);
    end = (end == std::string_view::npos) ? request.text.size() : end;
    if (start >= end) {
        return std::nullopt; // an empty line: nothing to format
    }
    return source::ByteSpan{start, end - start};
}

} // namespace

FormatResult format_on_type(const FormatRequest& request, std::size_t position, const std::string& trigger_character) {
    const LineEndings endings(request.text);
    const std::optional<source::ByteSpan> unit =
        typed_unit(with_text_of(endings, request), endings.in_text({position, 0}).offset, trigger_character);
    if (!unit) {
        FormatResult result;
        result.ok = true;
        return result;
    }
    return format_ranges(request, {endings.in_document(*unit)});
}

namespace {

// True when `keyword_offset` is preceded on its line only by exactly
// `expected_column` spaces (the canonical indentation: one level past the
// declaration, and nothing else sharing the line).
bool at_canonical_column(std::string_view text, std::size_t keyword_offset, std::size_t expected_column) {
    if (line_start_column(text, keyword_offset) != expected_column) {
        return false;
    }
    const std::size_t line_start = keyword_offset - expected_column;
    return text.substr(line_start, expected_column).find_first_not_of(' ') == std::string_view::npos;
}

// Exactly one space between a C++L clause keyword and its '(', around a
// comment written there too: `expects` and friends are not C++ control
// statements, so this repo's own SpaceBeforeParens: ControlStatements rule was
// never meant to apply to them.
bool has_canonical_spacing(const frontend::TokenStream& stream, const frontend::Clause& clause, std::size_t column) {
    const std::size_t begin = clause.keyword.end();
    const std::size_t end = clause.expression.offset - 1;
    return LineEndings(stream.text().substr(begin, end - begin)).text() ==
           gap_on_line(stream.text(), stream.comments(), begin, end, column + kIndentWidth);
}

} // namespace

// Reuses exactly the region detection the formatting engine uses: a style
// violation is nothing more than "this clause's actual column differs from
// the column the engine would place it at" (ARCHITECTURE.md: one engine, not
// a second, drifting notion of what canonical means).
std::vector<diagnostics::Diagnostic> check_style(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    std::vector<diagnostics::Diagnostic> out;
    const std::string_view text = stream.text();

    for (const ClauseRegion& region : collect_regions(stream, syntax)) {
        const std::size_t expected = region.declaration_column + kIndentWidth;
        for (const frontend::Clause* clause : region.clauses) {
            if (!at_canonical_column(text, clause->keyword.offset, expected)) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Warning;
                diagnostic.category = diagnostics::Category::Style;
                diagnostic.message =
                    "'" + std::string(keyword_spelling(clause->kind)) +
                    "' should begin its own continuation line, indented one level from the declaration";
                diagnostic.location = clause->location;
                out.push_back(std::move(diagnostic));
            }
            if (!has_canonical_spacing(stream, *clause, expected)) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Warning;
                diagnostic.category = diagnostics::Category::Style;
                diagnostic.message =
                    "'" + std::string(keyword_spelling(clause->kind)) + "' requires one space before '('";
                diagnostic.location = clause->location;
                out.push_back(std::move(diagnostic));
            }
        }
    }

    for (const ProofRegion& region : collect_proof_regions(stream, syntax)) {
        const std::size_t expected = region.declaration_column + kIndentWidth;
        if (!at_canonical_column(text, region.proves.keyword.offset, expected)) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Warning;
            diagnostic.category = diagnostics::Category::Style;
            diagnostic.message =
                "'proves' should begin its own continuation line, indented one level from the declaration";
            diagnostic.location = region.proves.location;
            out.push_back(std::move(diagnostic));
        }
        if (!has_canonical_spacing(stream, region.proves, expected)) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Warning;
            diagnostic.category = diagnostics::Category::Style;
            diagnostic.message = "'proves' requires one space before '('";
            diagnostic.location = region.proves.location;
            out.push_back(std::move(diagnostic));
        }
    }

    return out;
}

std::vector<SyntaxFix> syntax_fixes(const FormatRequest& request) {
    const auto stream = frontend::lex(request.text, request.virtual_path);
    diagnostics::Engine engine;
    const auto syntax = frontend::recognize(stream, engine, frontend::RecognitionMode::Edit);
    std::vector<SyntaxFix> fixes;
    for (const auto& law : syntax.laws) {
        const bool has_result = std::ranges::any_of(stream.tokens(), [&](const auto& token) {
            return token.span.offset >= law.range.span.offset && token.span.end() <= law.range.span.end() &&
                   token.is_identifier("result");
        });
        if (has_result)
            continue;
        for (const auto& clause : law.clauses) {
            if (clause.kind == frontend::ClauseKind::Ensures)
                fixes.push_back({"Replace Law 'ensures' with 'proves'", {{clause.keyword, "proves"}}});
        }
    }
    for (const auto& proof : syntax.proofs) {
        for (const auto& token : stream.tokens()) {
            if (token.span.offset >= proof.range.span.offset && token.span.end() <= proof.range.span.end() &&
                token.is_identifier("case"))
                fixes.push_back({"Use proof-only 'cases'", {{token.span, "cases"}}});
        }
    }
    return fixes;
}

} // namespace cppl::formatter
