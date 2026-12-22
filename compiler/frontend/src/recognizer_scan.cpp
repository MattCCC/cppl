// The recognizer's one pass over the tokens: every declaration and statement
// it reads.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "namespaces.hpp"
#include "recognizer_state.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::recognizer::at_declaration_start;
using detail::recognizer::at_statement_start;
using detail::recognizer::class_name_before;
using detail::recognizer::class_template_before;
using detail::recognizer::contradiction_statement_end;
using detail::recognizer::declarator_name_text;
using detail::recognizer::declarator_parameters;
using detail::recognizer::find_declarator_name;
using detail::recognizer::ghost_declaration_end;
using detail::recognizer::handlers_end;
using detail::recognizer::has_cppl_keyword;
using detail::recognizer::has_specification_clause;
using detail::recognizer::is_one_of;
using detail::recognizer::is_specifier;
using detail::recognizer::kSpecifiersAfterType;
using detail::recognizer::linkage_or_attribute_before;
using detail::recognizer::LoopClauses;
using detail::recognizer::matching_brace;
using detail::recognizer::matching_parenthesis;
using detail::recognizer::mem_initializers_end;
using detail::recognizer::Recognizer;
using detail::recognizer::record_unchecked_clauses;
using detail::recognizer::report;
using detail::recognizer::scope_kind_before;
using detail::recognizer::ScopeKind;
using detail::recognizer::skip_ordinary_declarator_suffix;
using detail::recognizer::specifier_introduces_declaration;
using detail::recognizer::specifiers_start;
using detail::recognizer::split_statement_end;
using detail::recognizer::trailing_return_type;
using detail::recognizer::try_explicit_instantiation;
using detail::recognizer::try_law;
using detail::recognizer::try_loop_clauses;
using detail::recognizer::try_proof;
using detail::recognizer::try_refinement_type;
using detail::recognizer::try_verified;
using detail::recognizer::written_between;

namespace {

// Whether the tokens from a declaration's first token to its declarator name
// can open a declaration: no statement keyword begins them, and outside
// brackets and template arguments they hold no operator that only an
// expression has. In `return f(1) + proves(0);` and `x = f(1) + ensures(0);`
// the words are the C++ names they are (SPEC.md WORD-008, GRAMMAR.md 53). A
// template header is no part of them: the declaration it heads begins after
// it, so the clauses are read once, from there.
bool declaration_prefix(const std::vector<Token>& tokens, std::size_t first, std::size_t name) {
    static constexpr auto kStatements = std::to_array<std::string_view>(
        {"return", "co_return", "co_yield", "co_await", "throw", "goto",   "case",    "if",     "else",  "while",
         "for",    "do",        "switch",   "delete",   "new",   "sizeof", "alignof", "typeid", "break", "continue"});
    // `&&` and `||` also join the constraints of a requires-clause.
    static constexpr auto kDeclarator = std::to_array<std::string_view>(
        {"::", "*", "&", "&&", "||", ",", "...", "~", "(", ")", "[", "]", "<", ">", ">>"});
    if (is_one_of(tokens[first], kStatements))
        return false;
    std::size_t brackets = 0;
    std::size_t angles = 0;
    for (std::size_t at = first; at < name; ++at) {
        const Token& token = tokens[at];
        if (token.is_identifier("template") && brackets == 0 && angles == 0 && at + 1 < name &&
            tokens[at + 1].is_punctuator("<") && (at == first || !tokens[at - 1].is_punctuator("::")))
            return false;
        if (token.kind != TokenKind::Punctuator)
            continue;
        if (std::ranges::find(kDeclarator, token.text) == kDeclarator.end() && brackets == 0 && angles == 0)
            return false;
        if (token.is_punctuator("(") || token.is_punctuator("["))
            ++brackets;
        else if ((token.is_punctuator(")") || token.is_punctuator("]")) && brackets > 0)
            --brackets;
        else if (token.is_punctuator("<") && brackets == 0)
            ++angles;
        else if (token.is_punctuator(">") && brackets == 0 && angles > 0)
            --angles;
        else if (token.is_punctuator(">>") && brackets == 0)
            angles = angles > 2 ? angles - 2 : 0;
    }
    return true;
}

// The first token after the attributes that lead the declaration at `first`:
// `[[...]]`, `__attribute__((...))`, `__declspec(...)` and `alignas(...)`, in
// any number and order. Attributes keep their C++ placement and meaning
// (GRAMMAR.md 40), so neither their words nor their parentheses are read as
// the declaration's.
std::size_t past_attributes(const std::vector<Token>& tokens, std::size_t first) {
    std::size_t at = first;
    while (at + 1 < tokens.size()) {
        if (tokens[at].is_punctuator("[") && tokens[at + 1].is_punctuator("[")) {
            std::size_t depth = 0;
            std::size_t close = at;
            for (; close < tokens.size(); ++close) {
                if (tokens[close].is_punctuator("["))
                    ++depth;
                else if (tokens[close].is_punctuator("]") && --depth == 0)
                    break;
            }
            if (close >= tokens.size() || !tokens[close - 1].is_punctuator("]"))
                return at;
            at = close + 1;
        } else if ((tokens[at].is_identifier("__attribute__") || tokens[at].is_identifier("__declspec") ||
                    tokens[at].is_identifier("alignas")) &&
                   tokens[at + 1].is_punctuator("(")) {
            const std::size_t close = matching_parenthesis(tokens, at + 1);
            if (close >= tokens.size())
                return at;
            at = close + 1;
        } else {
            return at;
        }
    }
    return at;
}

} // namespace

void Recognizer::open_scope(std::size_t brace) {
    const std::optional<std::vector<NamespaceStep>> opened =
        scopes.back() == ScopeKind::Namespace ? detail::namespace_opened(tokens, brace) : std::nullopt;
    if (!opened.has_value()) {
        open_namespaces.emplace_back();
        return;
    }
    NamespaceScope scope;
    const std::size_t begin = tokens[brace].span.end();
    scope.body = source::ByteSpan{begin, stream.text().size() - begin}; // until its `}` is read
    for (const std::optional<std::size_t>& around : std::views::reverse(open_namespaces)) {
        if (around) {
            scope.path = syntax.namespaces[*around].path;
            break;
        }
    }
    for (const NamespaceStep& step : *opened) {
        scope.path.push_back(step);
        // A namespace reopened without `inline` stays inline.
        if (!step.transparent && std::ranges::any_of(inline_namespaces, [&](const std::vector<NamespaceStep>& seen) {
                return seen.size() == scope.path.size() &&
                       std::ranges::equal(seen, scope.path, {}, &NamespaceStep::name, &NamespaceStep::name);
            })) {
            scope.path.back().transparent = true;
        } else if (step.transparent && !step.name.empty()) {
            inline_namespaces.push_back(scope.path);
        }
    }
    open_namespaces.emplace_back(syntax.namespaces.size());
    syntax.namespaces.push_back(std::move(scope));
}

void Recognizer::close_scope(std::size_t brace) {
    if (const std::optional<std::size_t> scope = open_namespaces.back(); scope.has_value()) {
        source::ByteSpan& body = syntax.namespaces[*scope].body;
        body.length = tokens[brace].span.offset - body.offset;
    }
    open_namespaces.pop_back();
}

// SPEC: FFI-011, ERASE-003, WORD-018. Only check this after the
// declaration has been distinguished from ordinary C++. A prefix left
// behind by erasure would attach to the next declaration in the file.
bool Recognizer::refused_prefix(std::size_t keyword, std::string_view what) {
    if (!linkage_or_attribute_before(tokens, keyword)) {
        if (specifiers_start(tokens, keyword) == keyword && !template_header_start(tokens, keyword))
            return false;
        report(engine, stream, tokens[keyword], diagnostics::Category::CpplSyntax,
               "a C++ specifier, attribute or template header cannot apply to " + std::string(what),
               "put the prefix on the runtime declaration it belongs to");
        return true;
    }
    report(engine, stream, tokens[keyword], diagnostics::Category::CpplSyntax,
           "a linkage specification or a GNU or Microsoft attribute cannot apply to " + std::string(what),
           std::string(what) + " is erased from the program and has no linkage, symbol or attributes. Declare "
                               "it without them (RFC 0032 CLI-029)");
    return true;
}

void Recognizer::read_declarations() {
    // A Law and a proof stand at namespace scope or directly in a class that
    // does (GRAMMAR.md 36). One in a class is stated of an object of that class,
    // which is recorded, so that class has to be one: a class template's members
    // are stated for no object until it is specialized, and a claim about a
    // class with no name could not be told apart from another's.
    const auto admitted_at = [&](std::size_t keyword, const std::string& subject, std::optional<ClassScope>& owner) {
        if (at_namespace_scope()) {
            return true;
        }
        if (!at_member_scope()) {
            report(engine, stream, tokens[keyword], diagnostics::Category::UnsupportedSemantics,
                   subject + " is declared outside namespace scope and class scope",
                   "Laws and proofs stand at namespace scope, or directly in a class declared there (GRAMMAR.md 36)");
            return false;
        }
        if (scope_templates.back()) {
            report(engine, stream, tokens[keyword], diagnostics::Category::UnsupportedSemantics,
                   subject + " is declared in a class template, whose objects exist only for each specialization",
                   "this implementation states a class-scope Law of the objects of one class; declare it in an "
                   "explicit specialization, or at namespace scope over a specialization's object");
            return false;
        }
        if (scope_names.back().empty()) {
            report(engine, stream, tokens[keyword], diagnostics::Category::UnsupportedSemantics,
                   subject + " is declared in a class with no name", "name the class whose objects it is stated of");
            return false;
        }
        owner = ClassScope{scope_bodies.back(), std::string(scope_names.back())};
        return true;
    };
    // SPEC: CXX-001, WORD-008, WORD-015, TEMPLATE-002. In C++20 a
    // concept may constrain a placeholder in a variable, parameter or result.
    // Keep a possible constraint intact for Clang to resolve. Explicit
    // contract clauses and a trailing return still identify a C++L function.
    bool verified_concept = false;
    bool pure_concept = false;
    const auto constrained_placeholder = [&](std::size_t word) {
        const bool imported = module_import && *module_import < word;
        if (!((tokens[word].is_identifier("verified") && (verified_concept || imported)) ||
              (tokens[word].is_identifier("pure") && (pure_concept || imported))))
            return false;
        if (word + 1 >= tokens.size())
            return false;
        const bool decltype_auto = word + 4 < tokens.size() && tokens[word + 1].is_identifier("decltype") &&
                                   tokens[word + 2].is_punctuator("(") && tokens[word + 3].is_identifier("auto") &&
                                   tokens[word + 4].is_punctuator(")");
        if (!tokens[word + 1].is_identifier("auto") && !decltype_auto)
            return false;
        const auto name = find_declarator_name(tokens, word);
        if (!name)
            return true;
        const auto open = declarator_parameters(tokens, *name);
        if (open >= tokens.size() || !tokens[open].is_punctuator("("))
            return true;
        const auto close = matching_parenthesis(tokens, open);
        if (close >= tokens.size())
            return true;
        const auto next = skip_ordinary_declarator_suffix(tokens, close + 1);
        return (next >= tokens.size() || !detail::recognizer::is_specification_clause(tokens[next])) &&
               !trailing_return_type(tokens, close + 1, next);
    };
    std::size_t index = 0;
    while (index < tokens.size() && tokens[index].kind != TokenKind::EndOfFile) {
        if (tokens[index].is_punctuator("{")) {
            scopes.push_back(scope_kind_before(tokens, index));
            scope_names.push_back(scopes.back() == ScopeKind::Class ? class_name_before(tokens, index)
                                                                    : std::string_view{});
            const bool in_template = !scope_templates.empty() && scope_templates.back();
            scope_templates.push_back(scopes.back() == ScopeKind::Class &&
                                      (in_template || class_template_before(tokens, index)));
            scope_bodies.push_back(tokens[index].span.end());
            open_scope(index);
            ++index;
            continue;
        }
        if (tokens[index].is_punctuator("}")) {
            if (!scopes.empty()) {
                scopes.pop_back();
                scope_names.pop_back();
                scope_templates.pop_back();
                scope_bodies.pop_back();
                close_scope(index);
            }
            ++index;
            continue;
        }

        if (tokens[index].is_identifier("concept") && index > 0 && index + 2 < tokens.size() &&
            (tokens[index - 1].is_punctuator(">") || tokens[index - 1].is_punctuator(">>")) &&
            tokens[index + 2].is_punctuator("=")) {
            verified_concept |= tokens[index + 1].is_identifier("verified");
            pure_concept |= tokens[index + 1].is_identifier("pure");
        }
        if (constrained_placeholder(index)) {
            ++index;
            continue;
        }

        // `verified` before a constructor or a destructor of the class it
        // stands in, after any ordinary specifiers. Neither declarator has a
        // return type, so the specifier is not otherwise read as introducing a
        // declaration. Each is recognized as a verified function below
        // (SPEC.md CONTRACT-011, CONTRACT-012).
        bool constructor_declaration = false;
        // The first token past the ordinary specifiers that may follow it.
        const auto past_specifiers = [&](std::size_t declarator) {
            while (declarator < tokens.size() && (is_one_of(tokens[declarator], kSpecifiersAfterType) ||
                                                  tokens[declarator].is_identifier("explicit"))) {
                ++declarator;
            }
            return declarator;
        };
        if (tokens[index].is_identifier("verified") && at_member_scope() &&
            at_declaration_start(tokens, index, stream.dialect()) && !scope_names.back().empty()) {
            const std::string_view class_name = scope_names.back();
            const std::size_t declarator = past_specifiers(index + 1);
            constructor_declaration = declarator + 1 < tokens.size() && tokens[declarator].is_identifier(class_name) &&
                                      tokens[declarator + 1].is_punctuator("(");
            const bool destructor = declarator + 2 < tokens.size() && tokens[declarator].is_punctuator("~") &&
                                    tokens[declarator + 1].is_identifier(class_name) &&
                                    tokens[declarator + 2].is_punctuator("(");
            constructor_declaration = constructor_declaration || destructor;
        } else if (!tolerant && tokens[index].is_identifier("verified") &&
                   at_declaration_start(tokens, index, stream.dialect())) {
            // Outside its class a constructor or a destructor is named by a
            // qualified declarator, `C::C(` or `C::~C(`, which has no return
            // type either. Each is read as a declaration, so its qualified
            // declarator is refused below with its reason.
            std::size_t declarator = past_specifiers(index + 1);
            while (declarator + 2 < tokens.size() && tokens[declarator].kind == TokenKind::Identifier &&
                   tokens[declarator + 1].is_punctuator("::") && tokens[declarator + 2].kind == TokenKind::Identifier &&
                   !tokens[declarator + 2].is_identifier(tokens[declarator].text)) {
                declarator += 2;
            }
            const bool qualified = declarator + 2 < tokens.size() && tokens[declarator].kind == TokenKind::Identifier &&
                                   tokens[declarator + 1].is_punctuator("::");
            const bool qualified_constructor = qualified && declarator + 3 < tokens.size() &&
                                               tokens[declarator + 2].is_identifier(tokens[declarator].text) &&
                                               tokens[declarator + 3].is_punctuator("(");
            const bool qualified_destructor = qualified && declarator + 4 < tokens.size() &&
                                              tokens[declarator + 2].is_punctuator("~") &&
                                              tokens[declarator + 3].is_identifier(tokens[declarator].text) &&
                                              tokens[declarator + 4].is_punctuator("(");
            if (qualified_constructor || qualified_destructor) {
                constructor_declaration = true;
            }
        }

        if ((tokens[index].is_identifier("while") || tokens[index].is_identifier("for")) && index + 1 < tokens.size() &&
            tokens[index + 1].is_punctuator("(")) {
            LoopSpecification loop;
            std::size_t next = index + 1;
            const std::size_t close = matching_parenthesis(tokens, index + 1);
            const LoopClauses found = close >= tokens.size()
                                          ? LoopClauses::None
                                          : try_loop_clauses(stream, index, close + 1, engine, loop, next);
            if (found != LoopClauses::None) {
                const auto body = std::ranges::find_if(verified_bodies, [index](const VerifiedBody& candidate) {
                    return candidate.open < index && index < candidate.close;
                });
                if (body == verified_bodies.end()) {
                    report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                           "a loop invariant outside a verified function would not be checked",
                           "mark the enclosing function 'verified' so its loop invariants become obligations");
                } else if (found == LoopClauses::Recognized) {
                    loop.function_index = body->function;
                    syntax.loops.push_back(std::move(loop));
                }
                index = next;
                continue;
            }
        }

        // do loop-clauses compound-statement while (condition);  (GRAMMAR.md 26)
        if (tokens[index].is_identifier("do") && index + 1 < tokens.size()) {
            LoopSpecification loop;
            std::size_t next = index + 1;
            const LoopClauses found = try_loop_clauses(stream, index, index + 1, engine, loop, next);
            if (found != LoopClauses::None) {
                const auto body = std::ranges::find_if(verified_bodies, [index](const VerifiedBody& candidate) {
                    return candidate.open < index && index < candidate.close;
                });
                if (body == verified_bodies.end()) {
                    report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                           "a loop invariant outside a verified function would not be checked",
                           "mark the enclosing function 'verified' so its loop invariants become obligations");
                } else if (found == LoopClauses::Recognized) {
                    loop.function_index = body->function;
                    syntax.loops.push_back(std::move(loop));
                }
                index = next;
                continue;
            }
        }

        if (tokens[index].is_identifier("contradiction") && !scopes.empty() && scopes.back() == ScopeKind::Block &&
            at_statement_start(tokens, index)) {
            if (const std::optional<std::size_t> terminator = contradiction_statement_end(tokens, index)) {
                written_contradictions.push_back(Written{index, *terminator});
                index = *terminator + 1;
                continue;
            }
        }

        if ((tokens[index].is_identifier("cases") || tokens[index].is_identifier("decompose")) && !scopes.empty() &&
            scopes.back() == ScopeKind::Block && at_statement_start(tokens, index)) {
            if (const std::optional<std::size_t> close = split_statement_end(tokens, index)) {
                written_splits.push_back(Written{index, *close});
                index = *close + 1;
                continue;
            }
        }

        // unsafe compound-statement  (GRAMMAR.md 22). The block's statements
        // are ordinary C++ and are read on as usual, so the scan goes on into it.
        if (tokens[index].is_identifier("unsafe") && index + 1 < tokens.size() &&
            tokens[index + 1].is_punctuator("{") && !scopes.empty() && scopes.back() == ScopeKind::Block &&
            at_statement_start(tokens, index)) {
            if (const std::size_t close = matching_brace(tokens, index + 1); close < tokens.size()) {
                written_unsafe_blocks.push_back(Written{index, close});
            }
            ++index;
            continue;
        }

        // ghost simple-declaration  (GRAMMAR.md 21, SPEC.md 25).
        if (tokens[index].is_identifier("ghost")) {
            const bool in_block =
                !scopes.empty() && scopes.back() == ScopeKind::Block && at_statement_start(tokens, index);
            if (in_block || at_declaration_start(tokens, index, stream.dialect())) {
                if (const std::optional<std::size_t> end = ghost_declaration_end(tokens, index)) {
                    written_ghosts.push_back(WrittenGhost{index, *end, in_block});
                    index = *end + 1;
                    continue;
                }
            }
        }

        if (!at_declaration_start(tokens, index, stream.dialect())) {
            ++index;
            continue;
        }

        // type name [(indices)] = base where (predicate);  (GRAMMAR.md 14, 16)
        if (tokens[index].is_identifier("type")) {
            RefinementType refinement;
            std::size_t next = index + 1;
            if (try_refinement_type(stream, index, engine, refinement, next)) {
                if (!refinement.name.empty() && !refused_prefix(index, "a refinement type")) {
                    if (at_namespace_scope()) {
                        syntax.refinement_types.push_back(std::move(refinement));
                    } else {
                        report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                               "refinement type '" + refinement.name + "' is declared outside namespace scope",
                               "this implementation recognizes refinement types at namespace scope only");
                    }
                }
                index = next;
                continue;
            }
        }

        // trusted law ... ;  (GRAMMAR.md 24, SPEC.md 27)
        //
        // The proposition is assumed rather than proved. It is recorded as an
        // explicit trusted assumption, counted in the trust report, and never
        // reported as proven.
        if (tokens[index].is_identifier("trusted") && index + 1 < tokens.size() &&
            tokens[index + 1].is_identifier("law")) {
            LawDeclaration law;
            ProofDeclaration body;
            std::size_t next = index + 2;
            if (try_law(stream, index + 1, engine, law, next, body, mode)) {
                if (!body.name.empty()) {
                    report(engine, stream, tokens[index], diagnostics::Category::CpplSyntax,
                           "a trusted Law ends with ';': an assumption cannot also have a proof body");
                    law.name.clear();
                }
                if (!law.name.empty() && refused_prefix(index, "a trusted law")) {
                    law.name.clear();
                }
                if (!law.name.empty()) {
                    if (at_namespace_scope()) {
                        law.trusted = true;
                        law.trusted_keyword = tokens[index].span;
                        law.keyword_location = stream.location_of(tokens[index]);
                        // `try_law` measured the declaration from `law`, so the
                        // span must be widened to cover `trusted` as well: the
                        // projector blanks exactly this span, and a keyword left
                        // behind would reach Clang as ordinary C++.
                        law.range.span = source::ByteSpan{tokens[index].span.offset,
                                                          law.range.span.end() - tokens[index].span.offset};
                        syntax.laws.push_back(std::move(law));
                    } else {
                        report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                               "a trusted law must be declared at namespace scope",
                               "a trusted assumption is a unit-level declaration, so that the trust report can "
                               "name it");
                    }
                }
                index = next;
                continue;
            }
            // A draft's `trusted law name(...)` with no clause yet. The tokens
            // are still ordinary C++, so recognition goes on through them.
            if (law.completeness == Completeness::AwaitingClause && at_namespace_scope()) {
                law.trusted = true;
                law.trusted_keyword = tokens[index].span;
                law.keyword_location = stream.location_of(tokens[index]);
                law.range.span =
                    source::ByteSpan{tokens[index].span.offset, law.range.span.end() - tokens[index].span.offset};
                syntax.laws.push_back(std::move(law));
            }
        }

        if (tokens[index].is_identifier("law")) {
            LawDeclaration law;
            ProofDeclaration body;
            std::size_t next = index + 1;
            if (try_law(stream, index, engine, law, next, body, mode)) {
                if (!law.name.empty() && !refused_prefix(index, "a law")) {
                    if (admitted_at(index, "law '" + law.name + "'", law.owner) || (tolerant && at_layout_scope())) {
                        if (!body.name.empty()) {
                            body.inline_law = syntax.laws.size();
                            body.owner = law.owner;
                            syntax.proofs.push_back(std::move(body));
                        }
                        syntax.laws.push_back(std::move(law));
                    }
                }
                index = next;
                continue;
            }
            if (law.completeness == Completeness::AwaitingClause && at_layout_scope()) {
                syntax.laws.push_back(std::move(law));
            }
        }

        // A proof is never trusted: `try_proof` refuses `trusted proof` by name.
        if (tokens[index].is_identifier("trusted") && index + 1 < tokens.size() &&
            tokens[index + 1].is_identifier("proof")) {
            ProofDeclaration refused;
            std::size_t next = index + 2;
            if (try_proof(stream, index + 1, engine, refused, next, mode)) {
                index = next;
                continue;
            }
        }

        // proof name(...) proves (...) { ... }  (GRAMMAR.md 4)
        if (tokens[index].is_identifier("proof")) {
            ProofDeclaration proof;
            std::size_t next = index + 1;
            if (try_proof(stream, index, engine, proof, next, mode)) {
                if (!proof.name.empty() && !refused_prefix(index, "a proof")) {
                    if (admitted_at(index, "proof '" + proof.name + "'", proof.owner) ||
                        (tolerant && at_layout_scope())) {
                        syntax.proofs.push_back(std::move(proof));
                    }
                }
                index = next;
                continue;
            }
            if (proof.completeness == Completeness::AwaitingClause && at_layout_scope()) {
                syntax.proofs.push_back(std::move(proof));
            }
        }

        if (tokens[index].is_identifier("template") && at_namespace_scope() &&
            at_declaration_start(tokens, index, stream.dialect())) {
            written_templates.push_back(index);
            ExplicitInstantiation instantiation;
            std::size_t next = index + 1;
            if (try_explicit_instantiation(stream, tokens, index, instantiation, next)) {
                syntax.explicit_instantiations.push_back(std::move(instantiation));
                index = next;
                continue;
            }
        }

        // unsafe T f(parameters);  (GRAMMAR.md 23, SPEC.md UNSAFE-001). Whether
        // this is C++L is decided once the unit has been read. `unsafe` never
        // waives what `verified` or `pure` asks for (UNSAFE-002), so it is not
        // combined with either.
        if (tokens[index].is_identifier("unsafe") && specifier_introduces_declaration(tokens, index)) {
            if (is_specifier(tokens, index + 1, "verified") || is_specifier(tokens, index + 1, "pure")) {
                report(engine, stream, tokens[index], diagnostics::Category::CpplSyntax,
                       "'unsafe' cannot be combined with '" + std::string(tokens[index + 1].text) + "'",
                       "an unsafe function is not verified: it marks a boundary whose safety is not established, so "
                       "it cannot also claim what '" +
                           std::string(tokens[index + 1].text) + "' asks to be checked (SPEC.md UNSAFE-002)");
                index += 2;
                continue;
            }
            written_unsafe_declarations.push_back(WrittenUnsafeDeclaration{index, at_namespace_scope()});
            ++index;
            continue;
        }

        if (tokens[index].is_identifier("verified") &&
            (constructor_declaration || specifier_introduces_declaration(tokens, index))) {
            VerifiedFunction verified;
            std::size_t next = index + 1;
            // A member function of a class that stands at namespace scope, or
            // in another such class, is verified with its implicit object
            // (SPEC.md CLASS-008). A class local to a function body is not:
            // its members are not declarations the trust report can name.
            const bool member = at_member_scope();
            if (try_verified(stream, index, engine, verified, next, member, !tolerant,
                             member ? scope_names.back() : std::string_view{})) {
                if (member) {
                    verified.class_name = scope_names.back();
                    verified.class_template = scope_templates.back();
                }
                // Each specialization has a return type of its own, and one
                // declaration states the contract of them all.
                if (!tolerant && verified.deduced_result.length != 0 &&
                    (verified.class_template || (verified.templated() && !verified.explicit_specialization))) {
                    const auto placeholder = std::ranges::find_if(
                        tokens.begin() + static_cast<std::ptrdiff_t>(index), tokens.end(),
                        [&](const Token& token) { return token.span.offset >= verified.deduced_result.offset; });
                    report(engine, stream, placeholder != tokens.end() ? *placeholder : tokens[index],
                           diagnostics::Category::UnsupportedSemantics,
                           "a deduced return type is not supported on a verified template",
                           "each specialization deduces a type of its own, and the contract's 'result' is a value "
                           "of one type written for all of them; write the return type, in terms of the template's "
                           "parameters where it depends on them (SPEC.md TEMPLATE-001, VERIFIED-009)");
                }
                if (!at_namespace_scope() && !member) {
                    report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                           "'verified' is applied outside namespace scope",
                           "this implementation verifies functions at namespace scope and member functions of "
                           "classes declared there");
                }
                if (at_namespace_scope() || member || (tolerant && at_layout_scope())) {
                    // `verified pure` is both: the contract is discharged here,
                    // and the function is still a candidate definition for the
                    // formal core.
                    if (is_specifier(tokens, index + 1, "pure")) {
                        PureMarker marker;
                        marker.keyword = tokens[index + 1].span;
                        marker.keyword_location = stream.location_of(tokens[index + 1]);
                        marker.function_name = verified.function_name;
                        marker.function_location = verified.function_location;
                        marker.function_offset = verified.function_offset;
                        marker.class_template_member = verified.class_template;
                        syntax.pure_markers.push_back(std::move(marker));
                    }
                    syntax.verified_functions.push_back(std::move(verified));
                    // A declaration without a body owns none. `next` is then past
                    // its `;`, and the braces after it are another function's.
                    if (next < tokens.size() && tokens[next].is_punctuator("{")) {
                        verified_bodies.push_back(
                            VerifiedBody{next, matching_brace(tokens, next), syntax.verified_functions.size() - 1});
                    } else if (syntax.verified_functions.back().function_try) {
                        verified_bodies.push_back(
                            VerifiedBody{next, handlers_end(tokens, next), syntax.verified_functions.size() - 1});
                        // A constructor's mem-initializers are no statements,
                        // so the walk goes on at the block they stand before.
                        if (tokens[next + 1].is_punctuator(":")) {
                            next = mem_initializers_end(tokens, next + 2);
                        }
                    }
                }
            }
            index = next;
            continue;
        }

        if (tokens[index].is_identifier("pure") && specifier_introduces_declaration(tokens, index)) {
            const std::optional<std::size_t> name = find_declarator_name(tokens, index);
            // `verified` before a return type is the modifier (WORD-015), so
            // after `pure` it is the modifiers in the wrong order; a `verified`
            // the declarator follows directly is the return type.
            if (is_specifier(tokens, index + 1, "verified") && specifier_introduces_declaration(tokens, index + 1)) {
                report(engine, stream, tokens[index + 1], diagnostics::Category::CpplSyntax,
                       "'verified' follows 'pure': the modifiers are written 'verified pure'",
                       "C++L function modifiers stand in 'verified pure' order (GRAMMAR.md 7, 50)");
                index += 2;
                continue;
            }
            if (is_specifier(tokens, index + 1, "unsafe")) {
                report(engine, stream, tokens[index + 1], diagnostics::Category::CpplSyntax,
                       "'unsafe' cannot be combined with 'pure'",
                       "an unsafe function is not verified: it marks a boundary whose safety is not established, so "
                       "it cannot also claim what 'pure' asks to be checked (SPEC.md UNSAFE-002)");
                index += 2;
                continue;
            }
            if (!name.has_value()) {
                report(engine, stream, tokens[index], diagnostics::Category::CpplSyntax,
                       "the 'pure' specifier applies to a function declaration",
                       "no function declarator follows this specifier");
            } else {
                std::size_t clause_index = 0;
                if (has_specification_clause(tokens, *name, clause_index)) {
                    report(engine, stream, tokens[clause_index], diagnostics::Category::UnsupportedSemantics,
                           "a contract on a function that is not 'verified' would not be "
                           "checked",
                           "mark the function 'verified' so its contract becomes an "
                           "obligation, or state the property as a law over it");
                    // This clause is never an obligation (Compile mode never
                    // accepts it, unchanged by the diagnostic above - see
                    // `Syntax::unchecked_clauses`), but the formatter/style
                    // checker still has to lay out whatever clause syntax was
                    // written, in every `RecognitionMode`, the same way it
                    // lays out any other syntactically well-formed,
                    // semantically unsupported construct.
                    record_unchecked_clauses(stream, index, *name, engine, syntax);
                } else if (!at_namespace_scope() &&
                           !(at_member_scope() &&
                             written_between(tokens, specifiers_start(tokens, index), *name, "static"))) {
                    // A static member function has no implicit object: it is a
                    // function, and pure as one is (SPEC.md CLASS-012). A member
                    // function with an implicit object is not a definition of its
                    // arguments alone.
                    report(engine, stream, tokens[index], diagnostics::Category::UnsupportedSemantics,
                           "'pure' is applied outside namespace scope",
                           "this implementation recognizes pure functions at namespace scope, and static member "
                           "functions of classes declared there");
                } else {
                    PureMarker marker;
                    marker.keyword = tokens[index].span;
                    marker.keyword_location = stream.location_of(tokens[index]);
                    marker.function_name = declarator_name_text(tokens, *name);
                    marker.function_location = stream.location_of(tokens[*name]);
                    marker.function_offset = tokens[*name].span.offset;
                    marker.class_template_member = at_member_scope() && scope_templates.back();
                    syntax.pure_markers.push_back(std::move(marker));
                }
            }
            ++index;
            continue;
        }

        // Any other function declaration carrying clauses. The specifier in
        // front of it is not one this implementation reads -- `inline`,
        // `static`, `constexpr`, or a macro that expands to `verified`, whose
        // expansion the formatter never sees because it lexes the source as
        // written rather than the preprocessed text the compiler recognizes.
        //
        // Nothing here is checked: this claims no contract and emits no
        // obligation, and the compiler's own reading of the declaration is
        // untouched. It exists so that clause syntax a developer actually
        // wrote is laid out rather than silently skipped, which is the same
        // reason the `pure` path above records one. Without it the formatter
        // is not idempotent in the way its users rely on: whether a clause
        // gets canonical layout would depend on which specifier happens to
        // precede it.
        //
        // No diagnostic accompanies this. The `pure` path's "would not be
        // checked" report is about `pure`, a C++L specifier whose author
        // plainly meant the contract to mean something. Here the leading
        // token may be an ordinary C++ specifier or an unexpanded macro, and
        // the Compile-mode recognizer reaches the same declaration through
        // the preprocessed stream where the macro is already `verified` -- so
        // warning would fire on correct, checked code.
        //
        // Two guards keep this from claiming a declaration that is already
        // spoken for. `specifiers_start` is the declaration's own first token,
        // and `at_declaration_start` is true both there and at each specifier
        // after it, so recording anywhere else would file two overlapping
        // regions for one declaration. `has_cppl_keyword` then yields to the
        // branches above, which read the declaration properly.
        std::size_t clause_index = 0;
        const std::size_t head = past_attributes(tokens, index);
        if (const std::optional<std::size_t> name = find_declarator_name(tokens, head == index ? index : head - 1);
            name.has_value() && specifiers_start(tokens, index) == index && !has_cppl_keyword(tokens, head, *name) &&
            declaration_prefix(tokens, head, *name) && has_specification_clause(tokens, *name, clause_index)) {
            record_unchecked_clauses(stream, index, *name, engine, syntax);
        }

        ++index;
    }
}

} // namespace cppl::frontend
