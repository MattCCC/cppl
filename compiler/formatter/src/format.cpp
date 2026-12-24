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
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::formatter {

using detail::add_tail;
using detail::apply_expression_edits;
using detail::ArmRegion;
using detail::canonical_premise_header;
using detail::canonical_statement_header;
using detail::ClauseRegion;
using detail::collect_arm_regions;
using detail::collect_block_statements;
using detail::collect_proof_regions;
using detail::collect_regions;
using detail::comes_before;
using detail::CpplStatement;
using detail::declaration_line;
using detail::declaration_start;
using detail::directive_spells_cppl;
using detail::gap_on_line;
using detail::keeps_every_byte;
using detail::kept_definition_bodies;
using detail::keyword_spelling;
using detail::kIndentWidth;
using detail::lay_out_clauses;
using detail::lay_out_cpp;
using detail::lay_out_refinements;
using detail::line_number;
using detail::line_start_column;
using detail::LineEndings;
using detail::make_arm_edit;
using detail::make_clause_edit;
using detail::make_proves_edit;
using detail::nested_block;
using detail::one_line_header;
using detail::operator_joints;
using detail::PlacedClause;
using detail::PredicateText;
using detail::ProofRegion;
using detail::read_for_layout;
using detail::RefinementTail;
using detail::requested_cpp_edits;
using detail::spans_overlap;
using detail::splits_operator;
using detail::template_header_before;
using detail::TemplateHeader;
using detail::touches_as_written;
using detail::type_brackets_as_parentheses;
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
    std::vector<ProofRegion> all_proof_regions = collect_proof_regions(stream, syntax);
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
    // The assumptions and the bindings of a right-hand side at the top of a
    // proof, each with its header. One inside a nested block is laid out with
    // that block (`make_arm_edit`).
    std::vector<std::pair<const frontend::ProofStatement*, CpplStatement>> premises;
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        for (const frontend::ProofStatement& statement : proof.statements) {
            const CpplStatement header = one_line_header(request.text, stream.comments(), statement);
            if (header.span.length != 0) {
                premises.emplace_back(&statement, header);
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

    // clang-format reads a C++L connective as the C++ tokens it is written
    // with and would space them apart; no edit of its may touch one.
    const std::vector<std::size_t> joints = operator_joints(stream);
    const std::string cpp_text = type_brackets_as_parentheses(request.text, stream);
    const std::vector<RefinementTail> refinements = lay_out_refinements(
        reading, request.text, cpp_text, request.clang_format, style_config, stem, result.diagnostics);

    std::vector<FormatEdit> edits;
    // What this layer lays out, whether the request reaches it or not, and what
    // stays as written: clang-format lays out the C++ around it (`lay_out_cpp`).
    std::vector<source::ByteSpan> cppl_spans;

    std::vector<CpplStatement> statements;
    for (const ClauseRegion& region : all_regions) {
        if (const std::optional<TemplateHeader> header =
                template_header_before(request.text, region.declaration_offset)) {
            cppl_spans.push_back(header->line_break);
        }
        const source::ByteSpan block = widen_over_whitespace(request.text, region.span);
        cppl_spans.push_back(block);
        // The mem-initializers of a constructor begin a line of their own, and
        // so does its body; clang-format breaks the lines between the two.
        if (region.body_break) {
            statements.push_back({block, CpplStatement::Form::Clauses});
            const std::size_t body = region.body_break->end() + 1;
            const bool empty = widen_over_whitespace(request.text, {body, 0}).end() == request.text.find('}', body);
            if (!empty) {
                statements.push_back({*region.body_break, CpplStatement::Form::EmptyBody});
            }
        }
    }
    for (const ProofRegion& region : all_proof_regions) {
        cppl_spans.push_back(widen_over_whitespace(request.text, region.span));
    }
    // A statement is withheld from its keyword on, a binding of a right-hand
    // side up to its `=`: the header may stand on the lines above the '{', and
    // the proposition it states is C++L (`==>`, `forall (T x) { P }`) that
    // clang-format would respace as C++. The line breaks and the indentation
    // before the keyword are clang-format's.
    for (const ArmRegion& region : all_arm_regions) {
        const std::size_t keyword = region.statement->keyword.offset;
        statements.push_back({{keyword, nested_block(*region.statement).end() - keyword}});
    }
    for (const auto& [statement, header] : premises) {
        statements.push_back(header);
    }
    for (const CpplStatement& statement : statements) {
        cppl_spans.push_back(statement.span);
    }
    for (const ArmRegion& region : all_arm_regions) {
        collect_block_statements(request.text, stream.comments(), *region.statement, statements);
    }
    // A refinement is C++ up to the end of its base type. One the request does
    // not reach stays as written.
    for (const RefinementTail& tail : refinements) {
        const std::string_view written = std::string_view(request.text).substr(tail.span.offset, tail.span.length);
        const std::string_view laid_out = overlaps_request(tail.span) ? tail.text : written;
        cppl_spans.push_back(tail.span);
        add_tail(statements, tail, laid_out);
        if (laid_out != written) {
            edits.push_back({tail.span, tail.text});
        }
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
    for (const CpplStatement& body : kept_definition_bodies(request.text, stream)) {
        cppl_spans.push_back(body.span);
        statements.push_back(body);
    }

    // A declaration led by a macro whose expansion the formatter cannot see
    // may not be C++L where it seems to be, or stand at another depth, so it
    // is neither laid out as C++L nor reflowed as C++: every byte of it stays.
    cppl_spans.insert(cppl_spans.end(), reading.as_written.begin(), reading.as_written.end());
    std::erase_if(statements,
                  [&](const CpplStatement& statement) { return touches_as_written(reading, statement.span); });

    // A declaration, a loop and a statement of C++L stand among those of C++,
    // so clang-format says where their lines begin.
    std::map<std::size_t, std::size_t> columns;
    for (const ClauseRegion& region : all_regions) {
        columns.emplace(declaration_line(request.text, region.declaration_offset), 0);
    }
    for (const ProofRegion& region : all_proof_regions) {
        columns.emplace(declaration_line(request.text, region.declaration_offset), 0);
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

    const auto line_column = [&](std::size_t declaration) {
        return columns[declaration_line(request.text, declaration)];
    };
    // What begins a line at the column of a declaration beside its clauses: the
    // declaration after its template header, and the body of a constructor
    // after its mem-initializers.
    const auto begin_line = [&](source::ByteSpan space, std::size_t column) {
        std::string line = "\n" + std::string(column, ' ');
        if (std::string_view(request.text).substr(space.offset, space.length) != line) {
            edits.push_back({space, std::move(line)});
        }
    };
    for (ClauseRegion& region : all_regions) {
        region.declaration_column = line_column(region.declaration_offset);
        if (const std::optional<TemplateHeader> header =
                template_header_before(request.text, region.declaration_offset);
            header && overlaps_request(header->line_break)) {
            begin_line(header->line_break, region.declaration_column);
        }
        if (const std::optional<source::ByteSpan>& space = region.body_break) {
            std::erase_if(*cpp_edits, [&](const FormatEdit& edit) { return edit.span.end() == space->end(); });
            if (overlaps_request(region.span) || overlaps_request(*space)) {
                begin_line(*space, region.declaration_column);
            }
        }
    }
    for (ProofRegion& region : all_proof_regions) {
        region.declaration_column = line_column(region.declaration_offset);
    }

    // Each predicate the request reaches, laid out through Clang in one batched
    // call (AGENTS.md 14: never reimplement C++ expression spacing) at the
    // column its clause is written at.
    std::erase_if(all_regions, [&](const ClauseRegion& region) { return !overlaps_request(region.span); });
    std::erase_if(all_proof_regions, [&](const ProofRegion& region) { return !overlaps_request(region.span); });
    std::vector<PlacedClause> clauses;
    for (const ClauseRegion& region : all_regions) {
        for (const frontend::Clause* clause : region.clauses) {
            clauses.push_back({clause, region.declaration_column + kIndentWidth});
        }
    }
    for (const ProofRegion& region : all_proof_regions) {
        clauses.push_back({&region.proves, region.declaration_column + kIndentWidth});
    }
    const PredicateText predicates = lay_out_clauses(reading, request.text, cpp_text, std::move(clauses),
                                                     request.clang_format, style_config, stem, result.diagnostics);
    for (const ClauseRegion& region : all_regions) {
        if (std::optional<FormatEdit> edit = make_clause_edit(request.text, stream.comments(), region, predicates);
            edit.has_value()) {
            edits.push_back(std::move(*edit));
        }
    }
    for (const ProofRegion& region : all_proof_regions) {
        if (std::optional<FormatEdit> edit = make_proves_edit(request.text, stream.comments(), region, predicates);
            edit.has_value()) {
            edits.push_back(std::move(*edit));
        }
    }
    // The header of a statement, from its keyword: `cases f {`, `let h : P = {`,
    // `assume h : P;` or, up to the right-hand side, `let h : P =`.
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
    for (const auto& [statement, header] : premises) {
        if (overlaps_request(header.span)) {
            laid_out.push_back(header);
            lay_out_header(header.span, canonical_premise_header(request.text, stream.comments(), *statement,
                                                                 columns[header.span.offset]));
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

// A pass has clang-format lay the C++ out as it is given, and its own edits can
// change that: the comments behind the first lines of a body are aligned with
// one behind the `{` of the body, which stands on the declarator's line until a
// clause block between the two has put it on its own.
// A whole document is therefore formatted again from its own output until a
// pass changes nothing, a bounded number of times, and the change is one edit
// over the bytes that differ, so formatting the result changes nothing. A
// range is formatted in one pass: its offsets name the text as it was.
FormatResult format_until_settled(const FormatRequest& request, const std::vector<source::ByteSpan>& ranges) {
    FormatResult first = format_ranges_once(request, ranges);
    if (!ranges.empty() || !first.ok || first.edits.empty()) {
        return first;
    }
    std::string current = apply_edits(request.text, first.edits);
    bool repeated = false;
    for (int pass = 1; pass < kMaxDocumentPasses; ++pass) {
        FormatRequest next = request;
        next.text = current;
        const FormatResult again = format_ranges_once(next, {});
        if (!again.ok || again.edits.empty()) {
            break;
        }
        current = apply_edits(current, again.edits);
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

// `edits`, sorted by `comes_before`, with what is inserted at an offset, such
// as the line break before a statement, joined to what replaces the bytes there,
// such as the statement's header. An editor that makes edits from the last to
// the first by their offsets alone would put the one into the other.
std::vector<FormatEdit> one_at_each_offset(std::vector<FormatEdit> edits) {
    std::vector<FormatEdit> joined;
    joined.reserve(edits.size());
    for (FormatEdit& edit : edits) {
        if (!joined.empty() && joined.back().span.offset == edit.span.offset) {
            joined.back().span.length += edit.span.length; // what is inserted has none
            joined.back().replacement += edit.replacement;
        } else {
            joined.push_back(std::move(edit));
        }
    }
    return joined;
}

} // namespace

std::string apply_edits(std::string_view text, const std::vector<FormatEdit>& edits) {
    return apply_expression_edits(text, {0, text.size()}, edits);
}

FormatResult format_ranges(const FormatRequest& request, const std::vector<source::ByteSpan>& ranges) {
    const LineEndings endings(request.text);
    std::vector<source::ByteSpan> requested;
    requested.reserve(ranges.size());
    for (const source::ByteSpan range : ranges) {
        requested.push_back(endings.in_text(range));
    }
    FormatResult result = format_until_settled(with_text_of(endings, request), requested);
    result.edits = one_at_each_offset(endings.in_document(std::move(result.edits), requested));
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
