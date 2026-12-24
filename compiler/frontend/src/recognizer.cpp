#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "objective_c.hpp"
#include "recognition.hpp"
#include "recognizer_state.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::recognizer::at_declaration_start;
using detail::recognizer::first_module_import;
using detail::recognizer::Recognizer;
using detail::recognizer::tokens_span;

namespace {

constexpr std::array<std::string_view, 24> kTypeKeywords = {
    "void",     "bool",     "char",   "char8_t", "char16_t", "char32_t", "wchar_t",   "short",
    "int",      "long",     "float",  "double",  "signed",   "unsigned", "auto",      "const",
    "volatile", "typename", "struct", "class",   "enum",     "decltype", "constexpr", "__int128"};

} // namespace

namespace detail::recognizer {

bool is_type_keyword(const Token& token) {
    return token.kind == TokenKind::Identifier && std::ranges::find(kTypeKeywords, token.text) != kTypeKeywords.end();
}

} // namespace detail::recognizer

namespace {

// Skips back over one `[[ ... ]]` attribute-specifier-seq element (two
// adjacent ']' immediately before `index`, matched back to their two
// adjacent '['), returning `index` unchanged if the tokens before it are not
// exactly that shape. `[[` lexes as two ordinary '[' tokens (this lexer has
// no digraph-style attribute token), so this matches bracket pairs, not a
// single punctuator.
std::size_t skip_back_over_attribute(const std::vector<Token>& tokens, std::size_t index) {
    if (index < 2 || !tokens[index - 1].is_punctuator("]") || !tokens[index - 2].is_punctuator("]")) {
        return index;
    }
    // Depth-balances every '[' against every ']' back to the pair started by
    // the outer '[' of '[[': since the attribute's two ']' both precede
    // `index`, a balanced scan naturally consumes both bracket pairs and
    // stops exactly at the outer '['.
    std::size_t depth = 0;
    std::size_t scan = index - 1;
    while (true) {
        if (tokens[scan].is_punctuator("]")) {
            ++depth;
        } else if (tokens[scan].is_punctuator("[")) {
            --depth;
            if (depth == 0) {
                break;
            }
        }
        if (scan == 0) {
            return index; // unbalanced: not an attribute after all
        }
        --scan;
    }
    return scan;
}

// The first token of a linkage specification for the one declaration after it,
// `extern "C"` or `extern "C++"` (C++ [dcl.link]), ending just before `index`,
// or `index` when the tokens before it are not one. The specification gives
// the declaration a language linkage, as braces around it would. Which
// languages there are is Clang's to say, so any string is read as one here.
std::size_t skip_back_over_linkage(const std::vector<Token>& tokens, std::size_t index) {
    if (index >= 2 && tokens[index - 1].kind == TokenKind::StringLiteral && tokens[index - 2].is_identifier("extern")) {
        return index - 2;
    }
    return index;
}

// The word of the specifier ending just before `index` with an operand in
// parentheses, or `index` when the tokens before it are not one: a GNU or
// Microsoft attribute, `__attribute__((visibility("hidden")))` or
// `__declspec(dllexport)`, as a function exported with C linkage is often
// spelled with, or a constructor's `explicit (sizeof(T) > 1)`.
std::size_t skip_back_over_specifier_operand(const std::vector<Token>& tokens, std::size_t index) {
    if (index < 3 || !tokens[index - 1].is_punctuator(")")) {
        return index;
    }
    std::size_t depth = 0;
    for (std::size_t scan = index - 1;; --scan) {
        if (tokens[scan].is_punctuator(")")) {
            ++depth;
        } else if (tokens[scan].is_punctuator("(") && --depth == 0) {
            const bool specifier = scan > 0 && (tokens[scan - 1].is_identifier("__attribute__") ||
                                                tokens[scan - 1].is_identifier("__declspec") ||
                                                tokens[scan - 1].is_identifier("explicit"));
            return specifier ? scan - 1 : index;
        }
        if (scan == 0) {
            return index; // unbalanced: not a specifier after all
        }
    }
}

} // namespace

namespace detail::recognizer {

// The first token of the declaration at `index`, walking back over the ordinary
// specifiers, a linkage specification and GNU and Microsoft attributes (RFC
// 0032 CLI-029), and `[[...]]` attributes (GRAMMAR.md 40: "Ordinary attributes
// keep their C++ placement") that may precede a C++L declaration. Each may
// repeat and they may appear in any relative order, so all are skipped back
// over together until none applies any more.
std::size_t specifiers_start(const std::vector<Token>& tokens, std::size_t index) {
    while (index > 0) {
        if (tokens[index - 1].is_identifier("static") || tokens[index - 1].is_identifier("inline") ||
            tokens[index - 1].is_identifier("constexpr") || tokens[index - 1].is_identifier("consteval") ||
            tokens[index - 1].is_identifier("virtual") || tokens[index - 1].is_identifier("extern") ||
            tokens[index - 1].is_identifier("explicit") || tokens[index - 1].is_identifier("export") ||
            tokens[index - 1].is_identifier("friend")) {
            --index;
            continue;
        }
        if (const std::size_t skipped =
                std::min({skip_back_over_attribute(tokens, index), skip_back_over_linkage(tokens, index),
                          skip_back_over_specifier_operand(tokens, index)});
            skipped != index) {
            index = skipped;
            continue;
        }
        break;
    }
    return index;
}

// Whether the specifiers before the declaration at `index` hold a linkage
// specification or a GNU or Microsoft attribute: what applies to the function
// or variable declared after it, and to nothing C++L erases (RFC 0032
// CLI-029).
bool linkage_or_attribute_before(const std::vector<Token>& tokens, std::size_t index) {
    for (std::size_t at = specifiers_start(tokens, index); at < index; ++at) {
        if ((tokens[at].is_identifier("extern") && at + 1 < index && tokens[at + 1].kind == TokenKind::StringLiteral) ||
            tokens[at].is_identifier("__attribute__") || tokens[at].is_identifier("__declspec")) {
            return true;
        }
    }
    return false;
}

} // namespace detail::recognizer

namespace {

// How many tokens back a template header is looked for. One longer is not
// recognized, so a C++L word after it stays the ordinary name Clang refuses.
constexpr std::size_t kMaxHeaderTokens = 4096;

// The words and the attribute bracket that begin a declaration a requires-clause
// may precede and C++L reads: `template <C T> requires D<T> verified ...`.
constexpr std::array<std::string_view, 15> kAfterConstraint = {
    "verified", "pure",  "unsafe", "static", "inline", "constexpr",     "consteval", "virtual",
    "extern",   "class", "struct", "union",  "friend", "__attribute__", "__declspec"};

// Whether the braces opened at `open` hold the requirements of a
// requires-expression, `requires { ... }` or `requires (T a) { ... }`, rather
// than a body, which no template header reaches back over.
bool holds_requirements(const std::vector<Token>& tokens, std::size_t open) {
    if (open == 0) {
        return false;
    }
    if (tokens[open - 1].is_identifier("requires")) {
        return true;
    }
    if (!tokens[open - 1].is_punctuator(")")) {
        return false;
    }
    const std::optional<std::size_t> parameters = detail::templates::bracket_start(tokens, open - 1, kMaxHeaderTokens);
    return parameters.has_value() && *parameters > 0 && tokens[*parameters - 1].is_identifier("requires");
}

} // namespace

namespace detail::recognizer {

// The `template` token of the header introducing the declaration at `index`,
// where there is one (GRAMMAR.md 39: "C++ owns template syntax"). The header
// precedes the declaration it introduces, e.g. `template <typename T>\nverified
// ...`, and ends with its parameter list or with a requires-clause. The scan
// back only finds a `template` to read from; the header it introduces has to
// end exactly at `index`.
//
// The span matters beyond recognition: a contract probe for a templated
// function names the template's parameters, so it has to be emitted under the
// same header the author wrote (SPEC.md 42).
std::optional<std::size_t> template_header_start(const std::vector<Token>& tokens, std::size_t index) {
    if (index == 0 || index >= tokens.size()) {
        return std::nullopt;
    }
    const Token& previous = tokens[index - 1];
    const bool list = previous.is_punctuator(">") || previous.is_punctuator(">>");
    const bool constraint =
        !list &&
        (previous.kind == TokenKind::Identifier || previous.is_punctuator(")") || previous.is_punctuator("}")) &&
        (tokens[index].is_punctuator("[") || is_one_of(tokens[index], kAfterConstraint));
    if (!list && !constraint) {
        return std::nullopt;
    }
    for (std::size_t scan = index; scan > 0 && index - scan < kMaxHeaderTokens;) {
        --scan;
        const Token& token = tokens[scan];
        if (token.is_punctuator(";") || token.is_punctuator("(") || token.is_punctuator("[") ||
            token.is_punctuator("{")) {
            return std::nullopt;
        }
        if (token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}")) {
            const std::optional<std::size_t> open = templates::bracket_start(tokens, scan, kMaxHeaderTokens);
            if (!open.has_value() || (constraint && token.is_punctuator("}") && !holds_requirements(tokens, *open))) {
                return std::nullopt;
            }
            scan = *open;
            continue;
        }
        if (token.is_identifier("template") && templates::header_end(tokens, scan) == index) {
            return scan;
        }
    }
    return std::nullopt;
}

// A declaration can begin here: at the start of the unit, or after a token that
// can only end a previous declaration, statement or label. In an Objective-C++
// unit, also after `@end` or the head of an Objective-C container, which C++
// has no syntax for (RFC 0032 CLI-007).
bool at_declaration_start(const std::vector<Token>& tokens, std::size_t index, Dialect dialect) {
    index = specifiers_start(tokens, index);
    // Skip back over each template header before applying the usual "previous
    // token ends a declaration/statement/label" rule: a member template defined
    // outside a class template has two.
    while (const std::optional<std::size_t> header = template_header_start(tokens, index)) {
        index = *header;
    }
    // MODULE-001. In an exported function template the export keyword
    // precedes the template head and stays on the native declaration.
    if (index && tokens[index - 1].is_identifier("export"))
        --index;
    if (index == 0) {
        return true;
    }
    const Token& previous = tokens[index - 1];
    return previous.is_punctuator(";") || previous.is_punctuator("{") || previous.is_punctuator("}") ||
           previous.is_punctuator(":") || after_objective_c_container(dialect, tokens, index);
}

std::size_t matching_parenthesis(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("(")) {
            ++depth;
        } else if (tokens[index].is_punctuator(")")) {
            --depth;
            if (depth == 0) {
                return index;
            }
        } else if (tokens[index].kind == TokenKind::EndOfFile) {
            break;
        }
    }
    return tokens.size();
}

std::size_t matching_bracket(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("[")) {
            ++depth;
        } else if (tokens[index].is_punctuator("]")) {
            --depth;
            if (depth == 0) {
                return index;
            }
        } else if (tokens[index].kind == TokenKind::EndOfFile) {
            break;
        }
    }
    return tokens.size();
}

std::size_t matching_brace(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("{")) {
            ++depth;
        } else if (tokens[index].is_punctuator("}")) {
            --depth;
            if (depth == 0) {
                return index;
            }
        } else if (tokens[index].kind == TokenKind::EndOfFile) {
            break;
        }
    }
    return tokens.size();
}

std::optional<ClauseKind> clause_kind(const Token& token) {
    if (token.is_identifier("decreases")) {
        return ClauseKind::Decreases;
    }
    if (token.is_identifier("proves")) {
        return ClauseKind::Proves;
    }
    if (token.is_identifier("ensures")) {
        return ClauseKind::Ensures;
    }
    if (token.is_identifier("expects")) {
        return ClauseKind::Expects;
    }
    return std::nullopt;
}

bool is_specification_clause(const Token& token) {
    return clause_kind(token).has_value() || token.is_identifier("invariant");
}

std::size_t past_clauses_and_body(const std::vector<Token>& tokens, std::size_t at) {
    while (at + 1 < tokens.size() && is_specification_clause(tokens[at]) && tokens[at + 1].is_punctuator("(")) {
        at = matching_parenthesis(tokens, at + 1) + 1;
    }
    if (at < tokens.size() && tokens[at].is_punctuator("{")) {
        at = matching_brace(tokens, at);
    }
    return std::min(at + 1, tokens.size());
}

} // namespace detail::recognizer

namespace {

// Why a clause of `kind` may not follow the clauses `seen`, or nothing when it
// may. `expects` and `ensures` may each be written several times, every other
// kind once; every `expects` precedes `invariant`, which precedes the
// conclusion, and a measure is last on both functions and loops (SPEC:
// CONTRACT-003, CONTRACT-024). `check_clause_sequence` refuses what this
// names, and `clauses_admitted` offers only what it does not.
std::optional<std::string> out_of_sequence(ClauseKind kind, const std::vector<ClauseKind>& seen, bool conclusion) {
    const std::string rule = " (SPEC.md CONTRACT-003, CONTRACT-024)";
    const std::string order =
        " (the order is every 'expects', then 'invariant', then every 'ensures' or the 'proves', then 'decreases')" +
        rule;
    const bool repeatable = kind == ClauseKind::Expects || kind == ClauseKind::Ensures;
    if (!repeatable && std::ranges::contains(seen, kind)) {
        // A measure is compared component by component, never conjoined.
        return kind == ClauseKind::Decreases
                   ? "use one 'decreases' clause; list the components of a lexicographic measure in it, as in "
                     "'decreases (outer, inner)' (SPEC.md CONTRACT-003, TERMINATION-004)"
                   : "use one '" + describe(kind) + "' clause; combine conjoined predicates with '&&'" + rule;
    }
    if (std::ranges::contains(seen, ClauseKind::Decreases)) {
        return "'" + describe(kind) + "' must precede 'decreases'" + order;
    }
    if (kind == ClauseKind::Expects && conclusion) {
        return "'expects' must precede the conclusion clause" + order;
    }
    if (kind == ClauseKind::Expects && std::ranges::contains(seen, ClauseKind::Invariant))
        return "'expects' must precede 'invariant'" + order;
    if (kind == ClauseKind::Invariant && conclusion)
        return "'invariant' must precede the conclusion clause" + order;
    return std::nullopt;
}

} // namespace

namespace detail::recognizer {

bool check_clause_sequence(const std::vector<Clause>& clauses, diagnostics::Engine& engine) {
    std::vector<ClauseKind> seen;
    bool conclusion = false;
    bool valid = true;
    for (const auto& clause : clauses) {
        if (std::optional<std::string> message = out_of_sequence(clause.kind, seen, conclusion)) {
            valid = false;
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category = diagnostics::Category::CpplSyntax;
            diagnostic.location = clause.location;
            diagnostic.message = std::move(*message);
            engine.report(std::move(diagnostic));
        }
        seen.push_back(clause.kind);
        conclusion = conclusion || clause.kind == ClauseKind::Ensures || clause.kind == ClauseKind::Proves;
    }
    return valid;
}

// A span from the first byte of `first` through the last byte of `last`.
source::ByteSpan tokens_span(const Token& first, const Token& last) {
    return source::ByteSpan{first.span.offset, last.span.end() - first.span.offset};
}

} // namespace detail::recognizer

std::vector<MeasureComponent> measure_components(const TokenStream& stream, const Clause& clause) {
    const std::vector<Token>& tokens = stream.tokens();
    const auto first = std::ranges::lower_bound(tokens, clause.expression.offset, {},
                                                [](const Token& token) { return token.span.offset; });
    const auto past = std::ranges::partition_point(first, tokens.end(), [&](const Token& token) {
        return token.kind != TokenKind::EndOfFile && token.span.end() <= clause.expression.end();
    });
    const auto last = static_cast<std::size_t>(past - tokens.begin());
    std::vector<MeasureComponent> components;
    std::size_t start = static_cast<std::size_t>(first - tokens.begin());
    const auto close = [&](std::size_t end) {
        MeasureComponent component;
        if (start < end) {
            component.expression = tokens_span(tokens[start], tokens[end - 1]);
            component.location = stream.location_of(tokens[start]);
        }
        components.push_back(component);
        start = end + 1;
    };
    // A comma inside brackets or template arguments separates no components. No
    // comparison is a measure, unless it is a condition, so `f<a, b>(c)` is one
    // component and never two that compare (SPEC.md TERMINATION-005).
    bool condition = false;
    for (std::size_t at = start; at < last; ++at) {
        const Token& token = tokens[at];
        if (token.is_punctuator(",")) {
            close(at);
            condition = false;
        } else if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            at = detail::templates::bracket_end(tokens, at).value_or(last) - 1;
        } else if (const std::optional<std::size_t> end =
                       detail::templates::arguments_end(tokens, at, last, condition)) {
            at = *end - 1;
        }
        condition = condition || token.is_punctuator("?");
    }
    close(last);
    return components;
}

std::string describe(ClauseKind kind) {
    switch (kind) {
        case ClauseKind::Decreases:
            return "decreases";
        case ClauseKind::Proves:
            return "proves";
        case ClauseKind::Ensures:
            return "ensures";
        case ClauseKind::Expects:
            return "expects";
        case ClauseKind::Invariant:
            return "invariant";
    }
    return "unknown";
}

std::string describe(ProofStatementKind kind) {
    switch (kind) {
        case ProofStatementKind::Reflexivity:
            return "refl";
        case ProofStatementKind::Exact:
            return "exact";
        case ProofStatementKind::Apply:
            return "apply";
        case ProofStatementKind::Assume:
            return "assume";
        case ProofStatementKind::Rewrite:
            return "rewrite";
        case ProofStatementKind::Contradiction:
            return "contradiction";
        case ProofStatementKind::Cases:
            return "cases";
        case ProofStatementKind::Decompose:
            return "decompose";
        case ProofStatementKind::Induction:
            return "induction";
        case ProofStatementKind::Let:
            return "let";
        case ProofStatementKind::Unread:
            return "unread";
    }
    return "unknown";
}

std::optional<ProofStatementKind> statement_keyword(std::string_view word) {
    for (const ProofStatementKind kind :
         {ProofStatementKind::Reflexivity, ProofStatementKind::Exact, ProofStatementKind::Apply,
          ProofStatementKind::Assume, ProofStatementKind::Rewrite, ProofStatementKind::Contradiction,
          ProofStatementKind::Cases, ProofStatementKind::Decompose, ProofStatementKind::Induction,
          ProofStatementKind::Let}) {
        if (describe(kind) == word) {
            return kind;
        }
    }
    return std::nullopt;
}

bool names_evidence(ProofStatementKind kind) {
    return kind == ProofStatementKind::Exact || kind == ProofStatementKind::Apply ||
           kind == ProofStatementKind::Rewrite || kind == ProofStatementKind::Contradiction;
}

namespace {

std::optional<source::SourceLocation> unread_in(const ProofStatement& statement) {
    if (statement.kind == ProofStatementKind::Unread) {
        return statement.location;
    }
    for (const ProofArm& arm : statement.arms) {
        for (const ProofStatement& inner : arm.statements) {
            if (std::optional<source::SourceLocation> unread = unread_in(inner)) {
                return unread;
            }
        }
    }
    for (const ProofStatement& inner : statement.body) {
        if (std::optional<source::SourceLocation> unread = unread_in(inner)) {
            return unread;
        }
    }
    return std::nullopt;
}

} // namespace

std::optional<source::SourceLocation> draft_only(const Syntax& syntax) {
    for (const LawDeclaration& law : syntax.laws) {
        if (law.completeness != Completeness::Whole) {
            return law.keyword_location;
        }
    }
    for (const ProofDeclaration& proof : syntax.proofs) {
        if (proof.completeness != Completeness::Whole) {
            return proof.keyword_location;
        }
        for (const ProofStatement& statement : proof.statements) {
            if (std::optional<source::SourceLocation> unread = unread_in(statement)) {
                return unread;
            }
        }
    }
    for (const PathContradiction& claim : syntax.path_contradictions) {
        if (std::optional<source::SourceLocation> unread = unread_in(claim.statement)) {
            return unread;
        }
    }
    for (const PathCaseSplit& split : syntax.path_splits) {
        if (std::optional<source::SourceLocation> unread = unread_in(split.statement)) {
            return unread;
        }
    }
    return std::nullopt;
}

std::vector<ClauseKind> clauses_admitted(ClauseOwner owner, const std::vector<Clause>& written, std::size_t at) {
    // What each declaration reads as a clause at all: `try_law` refuses
    // `ensures` and `decreases`, a proof has only its claim, and a verified
    // function refuses `proves` and may end with a measure.
    std::vector<ClauseKind> accepted;
    switch (owner) {
        case ClauseOwner::Law:
            accepted = {ClauseKind::Expects, ClauseKind::Proves};
            break;
        case ClauseOwner::Proof:
            accepted = {ClauseKind::Proves};
            break;
        case ClauseOwner::VerifiedFunction:
            accepted = {ClauseKind::Expects, ClauseKind::Invariant, ClauseKind::Ensures, ClauseKind::Decreases};
            break;
    }
    // A kind is admitted where the clauses with it written there pass the
    // check `check_clause_sequence` makes.
    std::vector<ClauseKind> admitted;
    for (const ClauseKind kind : accepted) {
        std::vector<ClauseKind> sequence;
        for (const Clause& clause : written) {
            if (clause.keyword.offset < at) {
                sequence.push_back(clause.kind);
            }
        }
        sequence.push_back(kind);
        for (const Clause& clause : written) {
            if (clause.keyword.offset >= at) {
                sequence.push_back(clause.kind);
            }
        }
        std::vector<ClauseKind> seen;
        bool conclusion = false;
        const bool in_order = std::ranges::all_of(sequence, [&](ClauseKind next) {
            const bool fits = !out_of_sequence(next, seen, conclusion).has_value();
            seen.push_back(next);
            conclusion = conclusion || next == ClauseKind::Ensures || next == ClauseKind::Proves;
            return fits;
        });
        if (in_order) {
            admitted.push_back(kind);
        }
    }
    return admitted;
}

bool detail::declaration_may_begin(const std::vector<Token>& tokens, std::size_t index) {
    return at_declaration_start(tokens, index);
}

const Clause* LawDeclaration::proposition() const {
    for (const Clause& clause : clauses) {
        if (clause.kind == ClauseKind::Proves) {
            return &clause;
        }
    }
    return nullptr;
}

const Clause* LawDeclaration::premise() const {
    for (const Clause& clause : clauses) {
        if (clause.kind == ClauseKind::Expects) {
            return &clause;
        }
    }
    return nullptr;
}

const Clause* VerifiedFunction::postcondition() const {
    for (const Clause& clause : clauses) {
        if (clause.kind == ClauseKind::Ensures) {
            return &clause;
        }
    }
    return nullptr;
}

std::vector<const Clause*> VerifiedFunction::preconditions() const {
    std::vector<const Clause*> found;
    for (const Clause& clause : clauses) {
        if (clause.kind == ClauseKind::Expects || clause.kind == ClauseKind::Invariant) {
            found.push_back(&clause);
        }
    }
    for (const auto& request : memory_requests)
        found.push_back(&request.access);
    return found;
}

const Clause* VerifiedFunction::measure() const {
    for (const Clause& clause : clauses) {
        if (clause.kind == ClauseKind::Decreases) {
            return &clause;
        }
    }
    return nullptr;
}

Syntax recognize(const TokenStream& stream, diagnostics::Engine& engine, RecognitionMode mode) {
    Recognizer recognizer(stream, engine, mode);
    recognizer.find_module_import();
    recognizer.read_declarations();
    recognizer.settle_contradictions();
    recognizer.settle_splits();
    recognizer.settle_unsafe();
    recognizer.settle_ghosts();
    recognizer.refuse_proof_syntax_in_unsafe();
    recognizer.read_validations();
    recognizer.find_template_definitions();
    return std::move(recognizer.syntax);
}

void Recognizer::warn_ordinary(std::size_t at, std::size_t other, std::string_view rest) {
    const bool imported = !tokens[other].is_identifier(tokens[at].text);
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Warning;
    diagnostic.category = diagnostics::Category::CpplSyntax;
    diagnostic.message = "'" + std::string(tokens[at].text) +
                         (imported ? "' may name an entity of a module this translation unit imports, so "
                                   : "' is also a name in this translation unit, so ") +
                         std::string(rest);
    diagnostic.location = stream.location_of(tokens[at]);
    diagnostic.notes.push_back(diagnostics::Note{imported ? "the module is imported here" : "the name is used here",
                                                 stream.location_of(tokens[other])});
    engine.report(std::move(diagnostic));
}

void Recognizer::find_module_import() {
    module_import = first_module_import(tokens);
}

} // namespace cppl::frontend
