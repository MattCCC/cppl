#pragma once

// The state the recognizer reads a unit in, and the token readers its passes
// share; each pass is defined in the recognizer_*.cpp file named for what
// it reads.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail::recognizer {

// Defined in recognizer.cpp.
bool is_type_keyword(const Token& token);

std::size_t specifiers_start(const std::vector<Token>& tokens, std::size_t index);

bool linkage_or_attribute_before(const std::vector<Token>& tokens, std::size_t index);

std::optional<std::size_t> template_header_start(const std::vector<Token>& tokens, std::size_t index);

bool at_declaration_start(const std::vector<Token>& tokens, std::size_t index, Dialect dialect = Dialect::Cpp);

std::size_t matching_parenthesis(const std::vector<Token>& tokens, std::size_t open);

std::size_t matching_bracket(const std::vector<Token>& tokens, std::size_t open);

std::size_t matching_brace(const std::vector<Token>& tokens, std::size_t open);

std::optional<ClauseKind> clause_kind(const Token& token);

bool is_specification_clause(const Token& token);

// The token past the clauses from `at` on and the body or `;` after them.
std::size_t past_clauses_and_body(const std::vector<Token>& tokens, std::size_t at);

inline void report(diagnostics::Engine& engine, const source::SourceLocation& location, diagnostics::Category category,
                   std::string message, std::string note = {}) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    diagnostic.location = location;
    if (!note.empty()) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), diagnostic.location});
    }
    engine.report(std::move(diagnostic));
}

inline void report(diagnostics::Engine& engine, const TokenStream& stream, const Token& token,
                   diagnostics::Category category, std::string message, std::string note = {}) {
    report(engine, stream.location_of(token), category, std::move(message), std::move(note));
}

// Defined in recognizer.cpp.
bool check_clause_sequence(const std::vector<Clause>& clauses, diagnostics::Engine& engine);

// `law` introduces a Law only when a contract clause follows the parameter
// list. Up to that point the token sequence is still ordinary C++ (a function
// returning a type named `law`, for instance), so nothing is reinterpreted
// until the clause makes the ordinary C++ reading impossible (SPEC.md 3.1).
// Index of the final identifier in a possibly qualified proof reference.
std::optional<std::size_t> evidence_identifier(const std::vector<Token>& tokens, std::size_t begin, std::size_t end);

bool read_proof_statements(const TokenStream& stream, std::size_t body_open, std::size_t body_close,
                           diagnostics::Engine& engine, std::vector<ProofStatement>& statements, unsigned nesting = 0,
                           bool draft = false);

// Reads the statements of the block from `body_open` to `body_close`, as
// `read_proof_statements` does. In a draft, a statement it cannot read is kept
// as `Unread` -- up to the `;` that ends it, or the `}` closing a block it
// opens -- and reading resumes after it, so the block is always read to its end.
bool read_block(const TokenStream& stream, std::size_t body_open, std::size_t body_close, diagnostics::Engine& engine,
                std::vector<ProofStatement>& statements, unsigned nesting, bool draft);

// Defined in recognizer.cpp.
source::ByteSpan tokens_span(const Token& first, const Token& last);

// Defined in recognizer_laws.cpp.
bool try_law(const TokenStream& stream, std::size_t index, diagnostics::Engine& engine, LawDeclaration& law,
             std::size_t& next_index, ProofDeclaration& body, RecognitionMode mode);

bool try_refinement_type(const TokenStream& stream, std::size_t index, diagnostics::Engine& engine,
                         RefinementType& refinement, std::size_t& next_index);

// Defined in recognizer_proofs.cpp.
bool try_proof(const TokenStream& stream, std::size_t index, diagnostics::Engine& engine, ProofDeclaration& proof,
               std::size_t& next_index, RecognitionMode mode);

// Defined in recognizer_declarators.cpp.
bool names_a_scope(const std::vector<Token>& tokens, std::size_t index);

bool is_specifier(const std::vector<Token>& tokens, std::size_t index, std::string_view word);

bool is_keyword(const Token& token);

// The decl-specifiers C++ admits after a type name, before the declarator:
// `verified const c{};` and `verified static s;` declare variables of a type
// named `verified`, and `verified constexpr f();` a function returning one.
inline constexpr auto kSpecifiersAfterType = std::to_array<std::string_view>(
    {"const", "volatile", "static", "extern", "inline", "constexpr", "consteval", "constinit", "virtual", "friend",
     "mutable", "thread_local", "typedef", "register"});

// Defined in recognizer_declarators.cpp.
bool is_one_of(const Token& token, std::span<const std::string_view> words);

std::size_t past_attributes(const std::vector<Token>& tokens, std::size_t first);

bool specifier_introduces_declaration(const std::vector<Token>& tokens, std::size_t index);

std::size_t declarator_name_end(const std::vector<Token>& tokens, std::size_t name);

std::size_t declarator_id_end(const std::vector<Token>& tokens, std::size_t name);

std::size_t declarator_start(const std::vector<Token>& tokens, std::size_t name);

std::size_t declarator_parameters(const std::vector<Token>& tokens, std::size_t name);

bool conversion_function(const std::vector<Token>& tokens, std::size_t name);

std::string declarator_name_text(const std::vector<Token>& tokens, std::size_t name);

std::optional<std::size_t> find_declarator_name(const std::vector<Token>& tokens, std::size_t index);

std::size_t qualified_name_start(const std::vector<Token>& tokens, std::size_t name);

// Defined in recognizer_functions.cpp.
bool try_explicit_instantiation(const TokenStream& stream, const std::vector<Token>& tokens, std::size_t index,
                                ExplicitInstantiation& instantiation, std::size_t& next_index);

// Defined in recognizer_declarators.cpp.
std::size_t skip_ordinary_declarator_suffix(const std::vector<Token>& tokens, std::size_t cursor);

// Defined in recognizer_functions.cpp.
bool has_specification_clause(const std::vector<Token>& tokens, std::size_t name_index, std::size_t& clause_index);

std::optional<std::size_t> scan_function_clauses(const TokenStream& stream, std::size_t cursor,
                                                 diagnostics::Engine& engine, std::vector<Clause>& clauses);

bool has_cppl_keyword(const std::vector<Token>& tokens, std::size_t index, std::size_t name_index);

bool record_unchecked_clauses(const TokenStream& stream, std::size_t keyword_index, std::size_t name_index,
                              diagnostics::Engine& engine, Syntax& syntax);

bool written_between(const std::vector<Token>& tokens, std::size_t from, std::size_t to, std::string_view word);

// The index of the `{` opening a constructor's body, past the mem-initializer
// list that begins at `from`, just after its `:`; `tokens.size()` when the
// list is not well formed.
std::size_t mem_initializers_end(const std::vector<Token>& tokens, std::size_t from);

// The `}` of the last handler of the function-try-block whose `try` is the
// token at `keyword`, or the number of tokens where it is not one.
std::size_t handlers_end(const std::vector<Token>& tokens, std::size_t keyword);

std::optional<std::vector<source::ByteSpan>> declaration_specifiers_among(const TokenStream& stream, std::size_t from,
                                                                          std::size_t name,
                                                                          diagnostics::Engine& engine);

std::vector<PlaceholderType> placeholder_types(const std::vector<Token>& tokens, std::size_t from, std::size_t to);

// Defined in recognizer_definitions.cpp. The class or namespace that the name at
// `first` is qualified by, the component before its last `::`, or nothing.
std::string_view qualifying_scope(const std::vector<Token>& tokens, std::size_t first);

// Defined in recognizer_definitions.cpp. The types of the parameters whose list
// opens at `open`, and the qualifiers and trailing return type after it up to
// `suffix_end`, as their tokens, without the names the parameters declare: what
// tells one function from another of its name, where two declarations spell
// their types alike.
std::string function_signature(const std::vector<Token>& tokens, std::size_t open, std::size_t suffix_end);

// What follows the parameter list that closes at `close`, up to `end`.
DeclaratorSuffix declarator_suffix(const std::vector<Token>& tokens, std::size_t close, std::size_t end);

std::optional<source::ByteSpan> trailing_return_type(const std::vector<Token>& tokens, std::size_t from,
                                                     std::size_t end);

// `verified` marks a function whose contract this implementation has to
// discharge. The clauses are delimited here; what they mean is settled once
// Clang has resolved them, like every other specification expression.
//
// `member` is whether the declaration stands in a class: a member function
// whose contract uses ordinary member lookup and `this` (SPEC.md CONTRACT-008).
// `refuse_unsupported` refuses here a member this implementation does not
// verify. A layout-only recognition keeps every well-formed declaration for the
// formatter, as it always has, so it does not refuse one.
inline bool try_verified(const TokenStream& stream, std::size_t index, diagnostics::Engine& engine,
                         VerifiedFunction& verified, std::size_t& next_index, bool member, bool refuse_unsupported,
                         std::string_view class_name = {}) {
    const std::vector<Token>& tokens = stream.tokens();
    next_index = index + 1;

    const std::optional<std::size_t> name = find_declarator_name(tokens, index);
    if (!name.has_value()) {
        report(engine, stream, tokens[index], diagnostics::Category::CpplSyntax,
               "the 'verified' specifier applies to a function declaration",
               "no function declarator follows this specifier");
        return false;
    }
    // A qualified declarator redeclares a function declared elsewhere: a
    // member of its class, or a function of its namespace. That declaration
    // states the contract, and this definition inherits it (SPEC.md
    // CONTRACT-005). A contract stated here instead would be resolved in a
    // scope the declaration's members are not named in.
    // A destructor's name follows its `~`, which follows the `::`.
    const bool qualified =
        *name > 0 && (tokens[*name - 1].is_punctuator("::") ||
                      (*name > 1 && tokens[*name - 1].is_punctuator("~") && tokens[*name - 2].is_punctuator("::")));
    if (refuse_unsupported && qualified) {
        report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
               "'verified' is applied to a qualified declarator, which redeclares a function declared elsewhere",
               "state the contract on the function's declaration -- a member function's on its declaration in the "
               "class -- and define it here without 'verified' or clauses; the definition inherits the contract "
               "(SPEC.md CONTRACT-005, CLASS-008)");
        return false;
    }
    // A friend declaration declares a function of the enclosing namespace and
    // grants it access; the function's own declaration there states the
    // contract (SPEC.md CONTRACT-005, D.5).
    if (refuse_unsupported && written_between(tokens, specifiers_start(tokens, index), *name, "friend")) {
        report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
               "'verified' is applied to a friend declaration, which redeclares a function of the enclosing "
               "namespace",
               "state the contract on the function's declaration at namespace scope and befriend it with a "
               "declaration without 'verified' or clauses; friendship grants access only (SPEC.md CONTRACT-005, "
               "D.5)");
        return false;
    }

    // A conversion function names a type where an operator function names its
    // operator, and states no return type before its name: the type it
    // converts to is the type it returns, and the contract's `result` is a
    // value of it (SPEC.md CONSTRUCT-063).
    const bool conversion = tokens[*name].is_identifier("operator") && conversion_function(tokens, *name);
    const std::size_t open = declarator_parameters(tokens, *name);
    if (open >= tokens.size() || !tokens[open].is_punctuator("(")) {
        return false;
    }
    const std::size_t close = matching_parenthesis(tokens, open);
    if (close >= tokens.size()) {
        return false;
    }

    // Whatever stands between the specifiers and the declarator is the return
    // type, and the contract's `result` is a value of it.
    std::size_t type_start = index + 1;
    const bool also_pure = is_specifier(tokens, type_start, "pure");
    if (also_pure) {
        ++type_start;
    }
    if (is_specifier(tokens, type_start, "unsafe")) {
        report(engine, stream, tokens[type_start], diagnostics::Category::CpplSyntax,
               "'unsafe' cannot be combined with 'verified'",
               "an unsafe function is not verified: it marks a boundary whose safety is not established, so it "
               "cannot also claim what 'verified' asks to be checked (SPEC.md UNSAFE-002)");
        return false;
    }
    // A constructor states no return type: its name is its class's, after
    // nothing but the specifiers a constructor admits, and its contract has no
    // `result` (SPEC.md CONTRACT-011, CLASS-004).
    bool constructor = member && !class_name.empty() && tokens[*name].is_identifier(class_name);
    for (std::size_t specifier = type_start; constructor && specifier < *name; ++specifier) {
        constructor = tokens[specifier].is_identifier("explicit") || tokens[specifier].is_identifier("inline") ||
                      tokens[specifier].is_identifier("constexpr");
        // `explicit (c)` states a condition (C++ [dcl.fct.spec]).
        if (tokens[specifier].is_identifier("explicit") && tokens[specifier + 1].is_punctuator("(")) {
            specifier = matching_parenthesis(tokens, specifier + 1);
        }
    }
    // Nor does a destructor: its name is `~` and its class's, after the
    // specifiers a destructor admits (SPEC.md CONTRACT-012, CLASS-005).
    bool destructor = member && !class_name.empty() && *name > type_start && tokens[*name - 1].is_punctuator("~") &&
                      tokens[*name].is_identifier(class_name) && *name + 1 < tokens.size() &&
                      tokens[*name + 1].is_punctuator("(");
    for (std::size_t specifier = type_start; destructor && specifier + 1 < *name; ++specifier) {
        destructor = tokens[specifier].is_identifier("inline") || tokens[specifier].is_identifier("constexpr") ||
                     tokens[specifier].is_identifier("virtual");
    }
    const std::size_t declarator = declarator_start(tokens, *name);
    if (type_start >= declarator && !constructor && !conversion) {
        report(engine, stream, tokens[index], diagnostics::Category::CpplSyntax,
               "a verified function states a return type before its name");
        return false;
    }
    if (conversion) {
        type_start = *name + 1;
    }
    const std::size_t type_end = conversion ? open : declarator;
    std::optional<std::vector<source::ByteSpan>> specifiers =
        constructor || destructor ? std::vector<source::ByteSpan>{}
                                  : declaration_specifiers_among(stream, type_start, type_end, engine);
    if (!specifiers.has_value()) {
        return false;
    }
    // `auto` naming a trailing return type (`auto f(...) -> T`) still states
    // the return type explicitly, just after the parameter list and its
    // qualifiers rather than before the name (GRAMMAR.md 43). Any other `auto`
    // in the type, wherever it stands among the specifiers, leaves the type of
    // `result` to the body, from which Clang deduces it.
    const std::size_t first_clause = skip_ordinary_declarator_suffix(tokens, close + 1);
    const std::optional<source::ByteSpan> trailing = trailing_return_type(tokens, close + 1, first_clause);
    for (std::size_t cursor = trailing.has_value() ? close + 1 : type_start;
         cursor < (trailing.has_value() ? first_clause : type_end) && !constructor && !destructor; ++cursor) {
        const source::ByteSpan& word = tokens[cursor].span;
        if (tokens[cursor].is_identifier("auto") &&
            (!trailing.has_value() || (word.offset >= trailing->offset && word.end() <= trailing->end()))) {
            verified.deduced_result = word;
            break;
        }
    }
    // An explicit object parameter (C++23) is written first, after `this`.
    const bool explicit_object = open + 1 < close && tokens[open + 1].is_identifier("this");
    std::vector<PlaceholderType> placeholders = placeholder_types(tokens, open + 1, close);

    const std::optional<std::size_t> scanned = scan_function_clauses(stream, first_clause, engine, verified.clauses);
    if (!scanned.has_value()) {
        return false;
    }
    std::size_t cursor = *scanned;

    const bool ordered = check_clause_sequence(verified.clauses, engine);
    if (!ordered && refuse_unsupported) {
        return false;
    }
    // A pure virtual member function's pure-specifier, `= 0`, stands after
    // the clauses and before the `;`: the declaration states its contract
    // and has no body (GRAMMAR.md 45, SPEC.md CLASS-016). Whether the
    // function is virtual, and so whether `= 0` is C++, is Clang's to say.
    std::size_t terminator = cursor;
    if (member && cursor + 2 < tokens.size() && tokens[cursor].is_punctuator("=") && tokens[cursor + 1].text == "0" &&
        tokens[cursor + 2].is_punctuator(";")) {
        terminator = cursor + 2;
    }
    const bool declaration_only = terminator < tokens.size() && tokens[terminator].is_punctuator(";");

    // A constructor's clauses precede its `:`; the mem-initializers after it
    // are part of its definition, which they run before the body (GRAMMAR.md
    // 38, SPEC.md CLASS-004).
    std::size_t body = cursor;
    if (constructor && cursor < tokens.size() && tokens[cursor].is_punctuator(":")) {
        body = mem_initializers_end(tokens, cursor + 1);
    }
    // The handlers of a function-try-block belong to the body, which they
    // follow. A constructor's mem-initializers then stand between the `try` and
    // the block's `{` (C++ [dcl.fct.def.general]).
    verified.function_try = body < tokens.size() && tokens[body].is_identifier("try");
    if (body < tokens.size() && !tokens[body].is_punctuator("{") && !tokens[body].is_punctuator("=") &&
        !verified.function_try && !declaration_only) {
        // A word or punctuator where only a clause, `;`, `= ...` or the body
        // may stand is refused at that token, never read as a declaration.
        report(engine, stream, tokens[body], diagnostics::Category::CpplSyntax,
               "'" + std::string(tokens[body].text) + "' cannot follow the clauses of verified function '" +
                   declarator_name_text(tokens, *name) + "': a clause, ';' or the body follows them");
        return false;
    }
    if (body >= tokens.size() || (!tokens[body].is_punctuator("{") && !verified.function_try && !declaration_only)) {
        report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
               "verified function '" + declarator_name_text(tokens, *name) + "' is declared but not defined here",
               "its obligation comes from the body, so this implementation verifies a "
               "function where it is defined");
        return false;
    }
    const std::size_t body_close = declaration_only        ? terminator
                                   : verified.function_try ? handlers_end(tokens, body)
                                                           : matching_brace(tokens, body);
    if (body_close >= tokens.size()) {
        return false;
    }

    verified.keyword = tokens[index].span;
    verified.keyword_location = stream.location_of(tokens[index]);
    // The header ends at its closing `>`, which is where the declaration's own
    // specifiers begin. Taking it to the `verified` keyword instead would carry
    // any `inline` or `static` between them into the generated probe, where
    // they do not belong.
    const std::size_t declaration_start = specifiers_start(tokens, index);
    verified.declaration_offset = tokens[declaration_start].span.offset;
    if (const std::optional<std::size_t> header = template_header_start(tokens, declaration_start);
        header.has_value()) {
        verified.template_header = source::ByteSpan{tokens[*header].span.offset, tokens[declaration_start].span.offset -
                                                                                     tokens[*header].span.offset};
        // `template <>` declares no parameters, so the `<` is immediately
        // followed by its `>`: an explicit specialization rather than a
        // template.
        verified.explicit_specialization = *header + 2 < tokens.size() && tokens[*header + 1].is_punctuator("<") &&
                                           tokens[*header + 2].is_punctuator(">");
    }
    // Under `template <>` an `auto` is C++'s error to report.
    if (!verified.explicit_specialization && !placeholders.empty()) {
        verified.placeholders = std::move(placeholders);
        verified.suffix = declarator_suffix(tokens, close, first_clause);
        verified.signature = function_signature(tokens, open, first_clause);
    }
    verified.function_name = declarator_name_text(tokens, *name);
    verified.function_location = stream.location_of(tokens[*name]);
    verified.function_offset = tokens[*name].span.offset;
    // A static member function has no implicit object, so its probes are
    // static members of the class and it is verified as a function is.
    verified.member = member;
    verified.static_member = member && written_between(tokens, declaration_start, *name, "static");
    verified.constructor = constructor;
    verified.destructor = destructor;
    if (destructor) {
        // Clang places a destructor where its `~` stands.
        verified.function_name = "~" + verified.function_name;
        verified.function_location = stream.location_of(tokens[*name - 1]);
        verified.function_offset = tokens[*name - 1].span.offset;
    }
    verified.return_type = constructor || destructor
                               ? source::ByteSpan{tokens[*name - (destructor ? 1 : 0)].span.offset, 0}
                               : source::ByteSpan{tokens[type_start].span.offset,
                                                  tokens[type_end].span.offset - tokens[type_start].span.offset};
    verified.declaration_specifiers = std::move(*specifiers);
    if (trailing.has_value()) {
        verified.trailing_return = *trailing;
    }
    if (explicit_object) {
        verified.explicit_object = tokens[open + 1].span;
    }
    verified.parameters =
        source::ByteSpan{tokens[open].span.end(), tokens[close].span.offset - tokens[open].span.end()};
    verified.clause_region = source::ByteSpan{tokens[first_clause].span.offset,
                                              tokens[cursor].span.offset - tokens[first_clause].span.offset};
    verified.body_end = tokens[body_close].span.end();
    verified.body_end_line = tokens[body_close].line;
    verified.body_end_column = tokens[body_close].column + 1;
    if (!declaration_only) {
        // A constructor's or a destructor's handlers do what no statement of a
        // body does (C++ [except.handle]), so its function-try-block reaches
        // Clang as it is written, and what a body opens with stands inside the
        // block's own `{`, which `handlers_end` has matched.
        const bool block = verified.function_try && (constructor || destructor);
        const bool initializes = block && tokens[body + 1].is_punctuator(":");
        const std::size_t brace = initializes ? mem_initializers_end(tokens, body + 2) : block ? body + 1 : body;
        const bool inside = block || !verified.function_try;
        verified.body_open = inside ? tokens[brace].span.end() : tokens[brace].span.offset;
        // TRUSTED-010. Only a complete leading request is proof syntax.
        // Leave ordinary calls, including a following separate statement, to Clang.
        for (std::size_t start = brace + 1; inside && start + 1 < body_close;) {
            if (!(tokens[start].is_identifier("readable") || tokens[start].is_identifier("writable")) ||
                !tokens[start + 1].is_punctuator("("))
                break;
            const auto end = matching_parenthesis(tokens, start + 1);
            if (end >= body_close || body_close - end < 6 || !tokens[end + 1].is_identifier("by") ||
                !tokens[end + 2].is(TokenKind::Identifier) || !tokens[end + 3].is_punctuator("("))
                break;
            const auto last = matching_parenthesis(tokens, end + 3);
            if (last >= body_close || !tokens[last + 1].is_punctuator(";"))
                break;
            MemoryRequest request;
            request.access = {ClauseKind::Expects, tokens[start].span, tokens_span(tokens[start], tokens[end]),
                              stream.location_of(tokens[start])};
            request.erased = {tokens[start].span.offset, tokens[last + 1].span.offset - tokens[start].span.offset};
            request.law = tokens[end + 2].text;
            for (auto arg = end + 4; arg < last; ++arg) {
                if (!tokens[arg].is(TokenKind::Identifier) ||
                    (arg + 1 < last && (!tokens[arg + 1].is_punctuator(",") || arg + 2 == last))) {
                    report(engine, stream, tokens[arg], diagnostics::Category::CpplSyntax,
                           "a memory Law argument must name a function parameter");
                    return false;
                }
                request.arguments.emplace_back(tokens[arg].text);
                if (arg + 1 < last)
                    ++arg;
            }
            verified.memory_requests.push_back(std::move(request));
            start = last + 2;
        }
        verified.body_open_line = tokens[brace].line;
        verified.body_open_column = tokens[brace].column + (inside ? 1 : 0);
    }

    // The body is walked as usual, so anything inside it is recognized exactly
    // as it would be in an ordinary function.
    next_index = declaration_only ? terminator + 1 : body;
    return true;
}

enum class ScopeKind : std::uint8_t {
    Namespace,
    Class,
    Block,
};

// Defined in recognizer_statements.cpp.
ScopeKind scope_kind_before(const std::vector<Token>& tokens, std::size_t brace);

std::string_view class_name_before(const std::vector<Token>& tokens, std::size_t brace);

bool class_template_before(const std::vector<Token>& tokens, std::size_t brace);

enum class LoopClauses : std::uint8_t {
    None,
    Recognized,
    Refused,
};

// Defined in recognizer_statements.cpp.
bool holds_a_statement(const std::vector<Token>& tokens, std::size_t open, std::size_t close);

LoopClauses try_loop_clauses(const TokenStream& stream, std::size_t index, std::size_t clause_start,
                             diagnostics::Engine& engine, LoopSpecification& loop, std::size_t& next_index);

std::optional<std::size_t> contradiction_statement_end(const std::vector<Token>& tokens, std::size_t keyword);

std::optional<std::size_t> ghost_declaration_end(const std::vector<Token>& tokens, std::size_t index);

bool ghost_declares(const std::vector<Token>& tokens, std::size_t index, std::size_t end);

std::optional<std::size_t> split_statement_end(const std::vector<Token>& tokens, std::size_t index);

bool admit_split_arms(diagnostics::Engine& engine, const ProofStatement& statement);

void split_claims(const ProofStatement& statement,
                  std::vector<std::pair<const ProofStatement*, const ProofArm*>>& found);

std::optional<std::size_t> first_module_import(const std::vector<Token>& tokens);

bool at_statement_start(const std::vector<Token>& tokens, std::size_t index);

// What recognize() reads a unit in: its tokens, the syntax read so far, the
// scopes the scan stands in, and the statements written with a C++L word,
// which are decided once the whole unit has been read. Each pass is one
// member, run in the order recognize() runs them.
struct Recognizer {
    Recognizer(const TokenStream& scanned, diagnostics::Engine& reported, RecognitionMode requested)
        : stream(scanned),
          engine(reported),
          mode(requested),
          tokens(stream.tokens()),
          tolerant(mode != RecognitionMode::Compile) {}

    const TokenStream& stream;
    diagnostics::Engine& engine;
    RecognitionMode mode;
    const std::vector<Token>& tokens = stream.tokens();
    Syntax syntax;

    std::vector<ScopeKind> scopes;
    [[nodiscard]] bool at_namespace_scope() const {
        return std::ranges::all_of(scopes, [](ScopeKind kind) { return kind == ScopeKind::Namespace; });
    }
    // GRAMMAR.md 36/38: Laws, proofs and verified member contracts also have
    // class scope, directly in a class (`at_member_scope` below). The formatter
    // (Edit mode) also lays out a construct Compile mode refuses where it
    // stands, a trusted Law in a class say, the way it lays out any other
    // syntactically well-formed but semantically unsupported input.
    [[nodiscard]] bool at_layout_scope() const {
        return std::ranges::all_of(
            scopes, [](ScopeKind kind) { return kind == ScopeKind::Namespace || kind == ScopeKind::Class; });
    }
    // Directly in a class that is itself declared at namespace scope or in
    // another such class: where a member function declaration stands.
    [[nodiscard]] bool at_member_scope() const {
        return !scopes.empty() && scopes.back() == ScopeKind::Class && at_layout_scope();
    }
    // Edit and Draft keep what Compile refuses; Draft keeps more still.
    const bool tolerant;

    // The token range of each verified body, so a loop's clauses can be tied to
    // the function whose obligations they become.
    struct VerifiedBody {
        std::size_t open = 0;
        std::size_t close = 0;
        std::size_t function = 0;
    };
    std::vector<VerifiedBody> verified_bodies;

    // Statements spelled `contradiction name;` or `contradiction name(...);` in
    // a function body. Which of them are claims is decided once the whole unit
    // has been read, because that depends on every other use of the word.
    struct Written {
        std::size_t keyword = 0;
        std::size_t terminator = 0;
    };
    std::vector<Written> written_contradictions;
    // Statements spelled `cases subject { ... }` or `decompose subject { ... }`
    // in a function body, decided like claims once the unit has been read. Their
    // arms are read whole, so a claim inside one is the split's, never a
    // statement of its own.
    std::vector<Written> written_splits;
    // Statements spelled `unsafe { ... }`, and declarations led by `unsafe`,
    // decided the same way: `unsafe {x}` constructs a temporary wherever
    // `unsafe` names a type (SPEC.md 3.1, GRAMMAR.md 22, 23).
    std::vector<Written> written_unsafe_blocks;
    struct WrittenUnsafeDeclaration {
        std::size_t keyword = 0;
        bool namespace_scope = false;
    };
    std::vector<WrittenUnsafeDeclaration> written_unsafe_declarations;
    // Declarations led by `ghost`, decided the same way: `ghost x = y;` declares
    // `x` wherever `ghost` names a type (GRAMMAR.md 21). One written where no
    // statement of a block begins is recorded too, so it can be refused by name.
    struct WrittenGhost {
        std::size_t keyword = 0;
        std::size_t terminator = 0;
        bool in_block = false;
    };
    std::vector<WrittenGhost> written_ghosts;
    // The name of each class scope, beside `scopes`: what a constructor or a
    // destructor of the innermost class is named. Empty for every other scope.
    std::vector<std::string_view> scope_names;
    // Whether each scope is a class template's, or a class's nested in one,
    // beside `scopes`: a member function there is instantiated with its class.
    std::vector<bool> scope_templates;
    // The byte after each scope's `{`, beside `scopes`: which scope it is.
    std::vector<std::size_t> scope_bodies;
    // Where each template is declared at namespace scope, by its first
    // `template`. Only a verified template declared without its body has them
    // read, for the definition that supplies it.
    std::vector<std::size_t> written_templates;
    // The namespace each open scope is, by its place in `syntax.namespaces`,
    // beside `scopes`: nothing for a scope that opens none. And the path of
    // each inline namespace seen, which only its first definition has to say.
    std::vector<std::optional<std::size_t>> open_namespaces;
    std::vector<std::vector<NamespaceStep>> inline_namespaces;
    void open_scope(std::size_t brace);
    void close_scope(std::size_t brace);

    // A module the unit imports may declare any name, in text not read here
    // (SPEC.md MODULE-001). In a unit that imports one, no word can be shown
    // to name nothing else, so the import stands for the other use that keeps
    // each statement below ordinary C++ (WORD-019).
    std::optional<std::size_t> module_import;

    [[nodiscard]] bool in_proof(const Token& token) const {
        const auto covers = [&token](const source::ByteSpan& span) {
            return token.span.offset >= span.offset && token.span.offset < span.end();
        };
        return std::ranges::any_of(syntax.proofs,
                                   [&covers](const ProofDeclaration& proof) { return covers(proof.range.span); }) ||
               std::ranges::any_of(syntax.laws,
                                   [&covers](const LawDeclaration& law) { return covers(law.range.span); });
    }
    [[nodiscard]] bool in_verified_body(std::size_t at) const {
        return std::ranges::any_of(verified_bodies,
                                   [at](const VerifiedBody& body) { return body.open < at && at < body.close; });
    }
    [[nodiscard]] bool in_split(std::size_t at) const {
        return std::ranges::any_of(
            written_splits, [at](const Written& written) { return written.keyword <= at && at <= written.terminator; });
    }
    // Warns that the statement led by the word at `at` is ordinary C++, since
    // `other` uses the word or imports a module that may declare it.
    void warn_ordinary(std::size_t at, std::size_t other, std::string_view rest);
    // The first use of `word` outside laws and proofs that `claimed` does not
    // hold, or else the module import that may declare it.
    template <class Claimed>
    [[nodiscard]] std::optional<std::size_t> other_use(std::string_view word, const Claimed& claimed) const {
        for (std::size_t at = 0; at < tokens.size(); ++at) {
            if (tokens[at].is_identifier(word) && !in_proof(tokens[at]) && !claimed(at)) {
                return at;
            }
        }
        return module_import;
    }
    // What an unsafe block holds is runtime code whose safety is not
    // established, so no statement inside one is a path the verifier walks.
    // Proof syntax there would state an obligation nothing discharges, and is
    // refused rather than dropped (SPEC.md UNSAFE-003).
    [[nodiscard]] bool inside_unsafe(std::size_t offset) const {
        return std::ranges::any_of(syntax.unsafe_blocks, [offset](const UnsafeBlock& block) {
            return offset > block.body.offset && offset < block.body.end();
        });
    }

    // Every declaration and statement the scan reads, in one pass over the tokens.
    bool refused_prefix(std::size_t keyword, std::string_view what);
    void read_declarations();

    // Whether the unit imports a module, which may declare any word.
    void find_module_import();

    // C++ first (SPEC.md 3.1, WORD-002). `contradiction name;` declares a
    // variable wherever `contradiction` names a type, and only Clang knows what
    // a name denotes. So a statement of that spelling is a claim only in a unit
    // that uses the word for nothing else, where it cannot be ordinary C++. The
    // word's uses inside laws and proofs are C++L's own and do not count; any
    // other use, a declaration in a header included, does. So are its uses
    // inside a split's arms, which belong to that split.
    void settle_contradictions();

    void settle_splits();

    void settle_unsafe();

    void settle_ghosts();

    // Proof syntax in an unsafe block, refused.
    void refuse_proof_syntax_in_unsafe();

    void read_validations();

    // The definitions of the function templates, and of the members of class
    // templates, that are declared verified without a body (recognizer_definitions.cpp).
    void find_template_definitions();
};

} // namespace cppl::frontend::detail::recognizer
