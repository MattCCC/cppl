// SPEC: CORRECT-002, CORRECT-007
// The loops of verified functions that state no measure, as the text alone
// tells them.

#include "cppl/frontend/unmeasured_loops.hpp"

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "recognizer_state.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <set>
#include <string_view>
#include <vector>

namespace cppl::frontend {

namespace {

using detail::recognizer::declarator_name_text;
using detail::recognizer::declarator_parameters;
using detail::recognizer::matching_brace;
using detail::recognizer::matching_parenthesis;
using detail::recognizer::past_attributes;
using detail::recognizer::qualifying_scope;
using detail::recognizer::scope_kind_before;
using detail::recognizer::ScopeKind;

// The first token that begins at `offset` or after it.
std::size_t token_at(const std::vector<Token>& tokens, std::size_t offset) {
    const auto found =
        std::ranges::lower_bound(tokens, offset, {}, [](const Token& token) { return token.span.offset; });
    return static_cast<std::size_t>(found - tokens.begin());
}

// Whether the parentheses that open at `open` hold what a range-based `for`
// iterates over: a `:` of their own, and not the two `;` of any other `for`.
bool range_based(const std::vector<Token>& tokens, std::size_t open) {
    const std::size_t close = matching_parenthesis(tokens, open);
    std::size_t ended = 0;
    bool ranged = false;
    for (std::size_t index = open + 1; index < close; ++index) {
        const Token& token = tokens[index];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            index = detail::templates::bracket_end(tokens, index).value_or(close) - 1;
        } else if (token.is_punctuator(";")) {
            ++ended;
        } else if (token.is_punctuator(":")) {
            ranged = true;
        }
    }
    return ranged && ended < 2;
}

// The first loop among the tokens from `first` to `last` that states no
// measure and is not an unsafe block's.
std::optional<std::size_t> first_unmeasured(const std::vector<Token>& tokens, const Syntax& syntax, std::size_t first,
                                            std::size_t last) {
    std::set<std::size_t> conditions; // each `while` that ends a `do` read before it
    for (std::size_t index = first; index + 1 < std::min(last, tokens.size()); ++index) {
        const Token& token = tokens[index];
        const bool repeats = token.is_identifier("do");
        const bool tests =
            (token.is_identifier("while") || token.is_identifier("for")) && tokens[index + 1].is_punctuator("(");
        if ((!repeats && !tests) || conditions.contains(index)) {
            continue;
        }
        if (std::ranges::any_of(syntax.unsafe_blocks, [&token](const UnsafeBlock& block) {
                return token.span.offset > block.body.offset && token.span.offset < block.body.end();
            })) {
            continue;
        }
        const auto stated = std::ranges::find(syntax.loops, token.span.offset,
                                              [](const LoopSpecification& loop) { return loop.keyword.offset; });
        if (stated != syntax.loops.end() && stated->decreases.has_value()) {
            if (repeats) {
                conditions.insert(matching_brace(tokens, token_at(tokens, stated->body_open) - 1) + 1);
            }
            continue;
        }
        if (token.is_identifier("for") && range_based(tokens, index + 1)) {
            continue;
        }
        return index;
    }
    return std::nullopt;
}

// The token past the body of the function whose declarator is named at `name`,
// or nothing where none is written. What follows a brace tells whether it is
// the body's: a mem-initializer, a requirement and a handler may have braces too.
std::optional<std::size_t> definition_end(const std::vector<Token>& tokens, std::size_t name) {
    std::size_t at = declarator_parameters(tokens, name);
    if (at >= tokens.size() || !tokens[at].is_punctuator("(")) {
        return std::nullopt;
    }
    while (at < tokens.size() && !tokens[at].is_punctuator(";") && !tokens[at].is_punctuator("=")) {
        const bool block = tokens[at].is_punctuator("{");
        if (!block && !tokens[at].is_punctuator("(") && !tokens[at].is_punctuator("[")) {
            ++at;
            continue;
        }
        at = detail::templates::bracket_end(tokens, at).value_or(tokens.size());
        if (block && at < tokens.size() && !tokens[at].is_punctuator("{") && !tokens[at].is_punctuator(",") &&
            !tokens[at].is_punctuator("&&") && !tokens[at].is_punctuator("||") && !tokens[at].is_identifier("catch")) {
            return at;
        }
    }
    return std::nullopt;
}

// Whether the unit declares a class named `name`, and gives that name to
// nothing that could stand for another class.
bool names_a_class(const std::vector<Token>& tokens, std::string_view name) {
    bool declared = false;
    bool renames = false;  // whether the declaration read is a typedef's
    std::size_t named = 0; // where the class head read names its class
    for (std::size_t index = 1; index < tokens.size(); ++index) {
        const Token& before = tokens[index - 1];
        if (before.is_punctuator(";") || before.is_punctuator("{") || before.is_punctuator("}")) {
            renames = false;
        }
        renames = renames || before.is_identifier("typedef");
        if (before.is_identifier("class") || before.is_identifier("struct") || before.is_identifier("union")) {
            named = past_attributes(tokens, index);
        }
        if (!tokens[index].is_identifier(name)) {
            continue;
        }
        if (index == named) {
            declared = true;
        } else if (renames || before.is_punctuator("}") || before.is_identifier("using") ||
                   before.is_identifier("namespace")) {
            return false;
        }
    }
    return declared;
}

// Whether the declarator named at `name` may be that of `declared`: it has the
// same name, and no class shows that it is another's.
bool may_define(const std::vector<Token>& tokens, std::size_t name, const VerifiedFunction& declared) {
    std::string_view wanted = declared.function_name;
    std::size_t first = name;
    if (declared.destructor) {
        if (name == 0 || !tokens[name - 1].is_punctuator("~")) {
            return false;
        }
        wanted.remove_prefix(1);
        --first;
    }
    if (!wanted.starts_with(tokens[name].text) || wanted != declarator_name_text(tokens, name)) {
        return false;
    }
    const std::string_view scope = qualifying_scope(tokens, first);
    if (scope.empty()) {
        return !declared.member;
    }
    return scope == declared.class_name || !names_a_class(tokens, scope);
}

} // namespace

std::vector<UnmeasuredLoop> unmeasured_loops(const TokenStream& stream, const Syntax& syntax) {
    const std::vector<Token>& tokens = stream.tokens();
    std::vector<UnmeasuredLoop> found;
    const auto read = [&](const VerifiedFunction& declared, std::size_t name, std::size_t first, std::size_t last) {
        if (const std::optional<std::size_t> loop = first_unmeasured(tokens, syntax, first, last)) {
            found.push_back(UnmeasuredLoop{declared.function_name, declared.keyword, tokens[name].span,
                                           tokens[*loop].span, stream.location_of(tokens[*loop])});
        }
    };
    std::vector<const VerifiedFunction*> apart;
    for (const VerifiedFunction& declared : syntax.verified_functions) {
        if (declared.body_open == 0) {
            apart.push_back(&declared);
            continue;
        }
        read(declared, token_at(tokens, declared.function_offset), token_at(tokens, declared.declaration_offset),
             token_at(tokens, declared.body_end));
    }
    // A definition apart from its declaration stands in a namespace.
    for (std::size_t index = 0; !apart.empty() && index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("{") && scope_kind_before(tokens, index) != ScopeKind::Namespace) {
            index = matching_brace(tokens, index);
            continue;
        }
        if (tokens[index].kind != TokenKind::Identifier) {
            continue;
        }
        for (const VerifiedFunction* declared : apart) {
            if (!may_define(tokens, index, *declared)) {
                continue;
            }
            if (const std::optional<std::size_t> end = definition_end(tokens, index)) {
                read(*declared, index, index, *end);
            }
        }
    }
    return found;
}

} // namespace cppl::frontend
