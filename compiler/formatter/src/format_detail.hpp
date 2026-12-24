#pragma once

// What the files of the formatter share: the regions it lays out and the
// functions that find, lay out and replace them (format.cpp drives them).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cppl::formatter::detail {

// A declaration or loop header's clause block: the span to replace, the
// comments before its first clause and after its last one included, the
// clauses to re-emit inside it in source order, and where the declaration or
// the loop stands (clauses are indented one level past it, per the canonical
// rule).
struct ClauseRegion {
    source::ByteSpan span;
    std::vector<const frontend::Clause*> clauses;
    // Its first byte, e.g. that of 'law', of 'while' or of the first specifier
    // or attribute before 'verified', behind its template header.
    std::size_t declaration_offset = 0;
    // The indentation of its line (`declaration_line`): as written until
    // clang-format, which indents that line, has laid the C++ out
    // (`lay_out_cpp`).
    std::size_t declaration_column = 0;
    // The whitespace before the '{' of a constructor's body, where
    // mem-initializers stand between it and the clauses.
    std::optional<source::ByteSpan> body_break = std::nullopt;
};

// Defined in format_clauses.cpp.
std::size_t line_start_column(std::string_view text, std::size_t offset);

std::size_t line_number(std::string_view text, std::size_t offset);

inline constexpr std::size_t kIndentWidth = 4; // .clang-format: IndentWidth 4

// Defined in format_clauses.cpp.
std::string_view keyword_spelling(frontend::ClauseKind kind);

// A clause's predicate as clang-format lays it out, looked up by its original
// offset. Populated once per `format_ranges_once` call from a single batched
// clang-format invocation (`lay_out_clauses`), so this layer relocates clauses
// and reads back Clang's own expression formatting rather than reimplementing
// operator spacing (AGENTS.md 14).
using PredicateText = std::unordered_map<std::size_t, std::string>;

// The offsets inside a C++L connective written as adjacent C++ tokens (`==>`,
// `<==>`, `=>`), where clang-format would part the tokens and so change
// the operator; and whether an edit touches one. Defined in format_clauses.cpp.
std::vector<std::size_t> operator_joints(const frontend::TokenStream& stream);
bool splits_operator(const FormatEdit& edit, const std::vector<std::size_t>& joints);

// Defined in format_clauses.cpp.
bool has_cppl_only_syntax(std::string_view predicate);
bool directive_spells_cppl(std::string_view directive);

std::string_view predicate_text(std::string_view text, source::ByteSpan span, const PredicateText& reformatted);

bool is_horizontal_or_newline(char c);

// A `template <...>` header with nothing but whitespace between it and the
// declaration it introduces.
struct TemplateHeader {
    std::size_t offset = 0;
    source::ByteSpan line_break; // the whitespace between its '>' and the declaration
};

// Defined in format_clauses.cpp.
std::optional<TemplateHeader> template_header_before(std::string_view text, std::size_t declaration_offset);

// A byte of the line whose indentation a declaration's is: the first one of the
// declaration, or of the template header before it. Defined in
// format_clauses.cpp.
std::size_t declaration_line(std::string_view text, std::size_t declaration_offset);

std::vector<ClauseRegion> collect_regions(const frontend::TokenStream& stream, const frontend::Syntax& syntax);

// The `proves (...)` of a proof, the fixed, single specification clause of the
// declaration (GRAMMAR.md 4), which the syntax does not hold as a `Clause`: it
// is laid out as the only clause of a block.
struct ProofRegion {
    source::ByteSpan span; // as a `ClauseRegion`'s
    frontend::Clause proves;
    std::size_t declaration_offset = 0; // as a `ClauseRegion`'s
    std::size_t declaration_column = 0;
};

// Defined in format_clauses.cpp.
std::vector<ProofRegion> collect_proof_regions(const frontend::TokenStream& stream, const frontend::Syntax& syntax);

source::ByteSpan widen_over_whitespace(std::string_view text, source::ByteSpan span);

// What stands before the '(' of `clause`, `expects `, where its keyword stands
// at `column`. A comment between the two stays there; what follows a line
// comment begins the next line, one level deeper. Defined in
// format_clauses.cpp.
std::string canonical_clause_head(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                  const frontend::Clause& clause, std::size_t column);

// `comments` are the unit's (`TokenStream::comments`).
std::optional<FormatEdit> make_clause_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                           const ClauseRegion& region, const PredicateText& reformatted);

std::optional<FormatEdit> make_proves_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                           const ProofRegion& region, const PredicateText& reformatted);

bool spans_overlap(source::ByteSpan lhs, source::ByteSpan rhs);

// The column after `written`, which begins at `column`. Defined in
// format_comments.cpp.
std::size_t end_column(std::string_view written, std::size_t column);

// The ends of a gap, the whitespace and comments between two tokens: where the
// one that begins at `offset` ends, and where the one that ends there begins.
// `comments` are the unit's (`TokenStream::comments`). Defined in
// format_comments.cpp.
std::size_t gap_end(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset);
std::size_t gap_begin(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset);

// What a gap between two tokens of a construct this layer writes out anew
// holds beside whitespace: its comments. `same_line` is what shares the line
// the gap starts on, as a comment after the ')' of a clause or after the '{',
// '}' or ';' of an arm does, and stays on that line. `lines` is every line
// after it, each begun by a line break and indented to its column.
struct GapComments {
    std::string same_line;
    std::string lines;
};

// The comments of [from, to), the lines after the first one at `column`. What
// stands before the gap ends at the column `end` once laid out, and the lines a
// block comment goes on over move with it. `comments` are the unit's
// (`TokenStream::comments`). Defined in format_comments.cpp.
GapComments gap_comments(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t from,
                         std::size_t to, std::size_t column, std::size_t end);

// [from, to), a gap between two tokens that stand on one line: one space, or
// its comments with one space around them. What follows a line comment begins
// the next line, at `column`. Defined in format_comments.cpp.
std::string gap_on_line(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t from,
                        std::size_t to, std::size_t column);

// `laid_out`, what `span` of `text` reads as once it is laid out, where it
// begins at `column`: the lines that a block comment in it goes on over move
// with the comment, by as many columns. Defined in format_comments.cpp.
std::string with_moved_comments(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                source::ByteSpan span, std::string_view laid_out, std::size_t column);

// Whether `span` stands on one line, but for the lines that a line comment
// begins or ends. Defined in format_comments.cpp.
bool on_one_line(std::string_view text, const std::vector<source::ByteSpan>& comments, source::ByteSpan span);

// `span`, which begins and ends at a token, with the comments between it and
// the tokens next to it. Defined in format_comments.cpp.
source::ByteSpan widen_over_comments(const frontend::TokenStream& stream, source::ByteSpan span);

// Whether `edit` writes again every byte it replaces that is not whitespace,
// and adds none: clauses it puts in grammar order keep theirs too. Defined in
// format_comments.cpp.
bool keeps_every_byte(std::string_view text, const FormatEdit& edit);

// Proof-arm layout (GRAMMAR.md 5.7-5.9): `cases`/`decompose`/`induction`
// share one canonical arm block - `label(bindings) => { ... }`, one blank
// line between consecutive arms, nested arms indented one level deeper than
// their enclosing arm - collected the same way clause regions are: one
// region per statement with arms, a canonical replacement built from it, an
// edit only when that replacement differs from source.
struct ArmRegion {
    const frontend::ProofStatement* statement = nullptr;
    std::size_t declaration_column = 0; // the cases/decompose/induction keyword's own column (`lay_out_cpp`)
};

// The braces a statement's nested block spans: the arms of a case split or an
// induction, or the body of a `let` (RFC 0024); empty for any other statement.
// Defined in format_arms.cpp.
source::ByteSpan nested_block(const frontend::ProofStatement& statement);

// `assume h : P;`, or `let h : P =` for a `let` (RFC 0024): its words and the
// comments between them single-spaced, its proposition as written. `column` is
// the statement's: what follows a line comment begins the next line one level
// deeper. Defined in format_arms.cpp.
std::string canonical_premise_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                     const frontend::ProofStatement& statement, std::size_t column);

// Whether the last byte before `offset` that is not whitespace belongs to a
// line comment (`comments` are the unit's, `TokenStream::comments`): what is
// joined to that line becomes part of the comment. Defined in
// format_comments.cpp.
bool ends_in_line_comment(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset);

// The header of a statement this layer lays out, up to what it introduces: a
// binding's (`canonical_premise_header`), or the keyword of a case split or an
// induction and its subject, `cases f `, up to the '{' of its arms, which
// stands at `column` on the next line where a line comment ends the header.
// Defined in format_arms.cpp.
std::string canonical_statement_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                       const frontend::ProofStatement& statement, std::size_t column);

// Defined in format_arms.cpp.
void collect_arm_regions(const std::vector<frontend::ProofStatement>& statements, std::vector<ArmRegion>& regions);

// The block of a region's statement, from its '{' to its '}'. `comments` are
// the unit's (`TokenStream::comments`), and `cpp_edits` clang-format's layout
// of the statements in the block (`collect_block_statements`).
std::optional<FormatEdit> make_arm_edit(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                        const ArmRegion& region, const std::vector<FormatEdit>& cpp_edits);

// The text clang-format is given, as long as `text`: the braces of a dependent
// type (`@Sigma(@Z n){@N}`) and the angle brackets of a type that C++ joins to
// a `=` (`@Seq<@Z>= s`) written as parentheses, and in a predicate a `*` or `&`
// that it would read as a declarator's (`a *(b + c)`) written as an operator
// that declares nothing. Defined in format_clang.cpp.
std::string type_brackets_as_parentheses(std::string_view text, const frontend::TokenStream& stream);
std::string operators_as_no_declarators(std::string text, const frontend::TokenStream& stream,
                                        const std::vector<source::ByteSpan>& predicates);

// A span of C++L among C++ statements and what clang-format is given in its
// place (`lay_out_cpp`).
struct CpplStatement {
    enum class Form : std::uint8_t {
        Loop,       // a case split, an induction or a binding with a body: `for(;;){ }`
        Name,       // an assumption: `xxxxx;`
        Assignment, // a binding of a right-hand side, up to its `=`: `xxxxx =`
        Block,      // the body of an arm, or the block of a statement in one: `{ }`
        Written,    // C++ in such a block: what is written there
        End,        // what ends a refinement's line before its `where`: `;`
        Word,       // the line that ends in a refinement's predicate: `xxxxx;`
        Body,       // a definition's body and its `;`, as wide as its first line: `xxxxx   ;`
        Clauses,    // the clauses before a constructor's `:`: the start of another one, `;a()`
        EmptyBody,  // the whitespace before the '{' of a constructor's body: the other one's, `{}`
    };
    source::ByteSpan span;
    Form form = Form::Loop;
};

// The bodies of mathematical definitions that are kept as written, from their
// first word to their `;`: those in which a quantifier stands beside another
// proposition, `= (forall(T a) { P } && Q) && R;`, or within one. Defined in
// format_clauses.cpp.
std::vector<CpplStatement> kept_definition_bodies(std::string_view text, const frontend::TokenStream& stream);

// What `canonical_premise_header` writes of a statement without a block: an
// assumption whole, a binding up to its `=`, and nothing, an empty span, of any
// other statement. Defined in format_arms.cpp.
CpplStatement one_line_header(std::string_view text, const std::vector<source::ByteSpan>& comments,
                              const frontend::ProofStatement& statement);

// What the block of `statement` holds: the blocks in it and its statements,
// each of them C++ to clang-format but for a header this layer lays out.
// Defined in format_arms.cpp.
void collect_block_statements(std::string_view text, const std::vector<source::ByteSpan>& comments,
                              const frontend::ProofStatement& statement, std::vector<CpplStatement>& statements);

// The order edits are made in: what is inserted at an offset stands before what
// replaces the bytes there. Defined in format_clauses.cpp.
bool comes_before(const FormatEdit& lhs, const FormatEdit& rhs);

// The line endings of a document. The formatter lays out a text whose lines end
// in LF; a document may end its own in CR LF, all of them or some. Defined in
// format_lines.cpp.
class LineEndings {
  public:
    explicit LineEndings(std::string_view document);

    // The document with LF for every CR LF.
    [[nodiscard]] const std::string& text() const {
        return text_;
    }

    // The bytes of `text()` that a span of the document names, and the other
    // way round.
    [[nodiscard]] source::ByteSpan in_text(source::ByteSpan span) const;
    [[nodiscard]] source::ByteSpan in_document(source::ByteSpan span) const;

    // `edits` of `text()` as edits of the document. Every line they write ends
    // as most lines of the document do, and so does every other line `ranges`
    // reach, all of them where there are none: C++ reads LF and CR LF as the
    // same one new-line, in a raw string too.
    [[nodiscard]] std::vector<FormatEdit> in_document(std::vector<FormatEdit> edits,
                                                      const std::vector<source::ByteSpan>& ranges) const;

  private:
    std::string text_;
    std::vector<std::size_t> returns_; // the LF of each CR LF, as an offset in `text_`
    bool crlf_ = false;                // whether most lines end in CR LF
};

// clang-format's layout of the C++ around what this layer lays out or keeps,
// and the part of it a request asks for. Defined in format_clang.cpp.
std::optional<std::vector<FormatEdit>> lay_out_cpp(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                                   const std::vector<source::ByteSpan>& excluded_spans,
                                                   const std::vector<CpplStatement>& statements,
                                                   std::map<std::size_t, std::size_t>& columns,
                                                   const std::string& clang_format, const std::string& style_config,
                                                   const std::string& stem, std::vector<diagnostics::Diagnostic>& out);
std::vector<FormatEdit> requested_cpp_edits(std::string_view text, std::vector<FormatEdit> edits,
                                            const std::vector<std::pair<std::size_t, std::size_t>>& line_ranges,
                                            const std::vector<source::ByteSpan>& excluded_spans,
                                            const std::vector<CpplStatement>& statements);

std::vector<FormatEdit> format_expression_spans(std::string_view text, const std::vector<source::ByteSpan>& spans,
                                                const std::string& clang_format, const std::string& style_config,
                                                const std::string& stem, std::vector<diagnostics::Diagnostic>& out);

std::string apply_expression_edits(std::string_view text, source::ByteSpan span, const std::vector<FormatEdit>& edits);

// The unit as the formatter lays it out: read as written, or, where a macro
// leads a C++L declaration (`EXPORT_API verified int f(...)`), with the macro
// blanked, as the compiler reads past it once it is expanded. Defined in
// format_macros.cpp.
struct LayoutReading {
    std::unique_ptr<std::string> blanked; // the text `stream` reads, where it is not the request's own
    frontend::TokenStream stream;
    frontend::Syntax syntax;
    // Each declaration led by macros the file defines as what CPPL reads past:
    // its keyword's first byte, and the declaration's own.
    std::map<std::size_t, std::size_t> declaration_starts;
    // Each declaration led by a macro whose expansion the formatter cannot
    // see, from its line to its end, which is left exactly as written.
    std::vector<source::ByteSpan> as_written;
};

// What follows the base type of a refinement, from the end of that type through
// the `;`, and how it is laid out: ` where (P);` where the declaration fits the
// column limit on one line, and otherwise a line break, the indentation of a
// continuation line and `where (P);`, the predicate broken as an expression
// there.
struct RefinementTail {
    source::ByteSpan span;
    std::size_t column = 0; // the declaration's
    std::string text;
};

// Lays out the tail of every refinement of the unit, or the predicates of
// `clauses`, in one run of clang-format. A proposition that holds a quantifier
// (`has_cppl_only_syntax`) is kept as written, and what stands beside it is
// laid out around it. `cpp_text` is `text` as `type_brackets_as_parentheses`
// gives it. Defined in format_predicates.cpp.
std::vector<RefinementTail> lay_out_refinements(const LayoutReading& reading, std::string_view text,
                                                std::string_view cpp_text, const std::string& clang_format,
                                                const std::string& style_config, const std::string& stem,
                                                std::vector<diagnostics::Diagnostic>& out);

// A clause, and the column its keyword is written at.
struct PlacedClause {
    const frontend::Clause* clause = nullptr;
    std::size_t column = 0;
};

PredicateText lay_out_clauses(const LayoutReading& reading, std::string_view text, std::string_view cpp_text,
                              std::vector<PlacedClause> clauses, const std::string& clang_format,
                              const std::string& style_config, const std::string& stem,
                              std::vector<diagnostics::Diagnostic>& out);

// Adds what clang-format is given for `tail` when it reads `text`: a name as
// wide as it after the base type, or, where it stands on lines of its own, the
// end of that type's line and a name as wide as the last of them. Defined in
// format_predicates.cpp.
void add_tail(std::vector<CpplStatement>& statements, const RefinementTail& tail, std::string_view text);

LayoutReading read_for_layout(std::string_view text, std::string_view path);

// The first byte of the declaration whose keyword, or the first specifier
// before it, starts at `offset`: before the macros leading it, where it has any.
std::size_t declaration_start(const LayoutReading& reading, std::size_t offset);

// Whether an edit over `span` would change a declaration left as written.
bool touches_as_written(const LayoutReading& reading, source::ByteSpan span);

} // namespace cppl::formatter::detail
