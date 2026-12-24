// The definitions of templates written apart from the verified declarations
// that state their contracts.

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "recognizer_state.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

namespace detail::recognizer {

namespace {

// The tokens from `from` to `to`, one space after each. A parameter in `names`
// is written as its place in the list, whatever it is called.
std::string spelled(const std::vector<Token>& tokens, std::size_t from, std::size_t to,
                    const std::vector<std::string_view>& names) {
    std::string text;
    for (std::size_t index = from; index < to; ++index) {
        const auto named = std::ranges::find(names, tokens[index].text);
        const bool member = tokens[index - 1].is_punctuator("::") || tokens[index - 1].is_punctuator(".") ||
                            tokens[index - 1].is_punctuator("->");
        if (tokens[index].kind == TokenKind::Identifier && !member && named != names.end()) {
            text += "#" + std::to_string(named - names.begin());
        } else {
            text += tokens[index].text;
        }
        text += ' ';
    }
    return text;
}

// The parameter declaration from `from` to `to` without the name it declares,
// which is added to `names`, and its default argument: two declarations of one
// function may differ in both. A name is the last identifier after a type; the
// last component of a qualified name is the type.
std::string spelled_type(const std::vector<Token>& tokens, std::size_t from, std::size_t to,
                         std::vector<std::string_view>& names) {
    std::string_view declared;
    std::size_t last = from;
    std::size_t angles = 0;
    while (last < to && (angles != 0 || !tokens[last].is_punctuator("="))) {
        if (tokens[last].is_punctuator("<")) {
            ++angles;
        } else if (tokens[last].is_punctuator(">") && angles > 0) {
            --angles;
        } else if (tokens[last].is_punctuator(">>")) {
            angles = angles > 2 ? angles - 2 : 0;
        }
        last = tokens[last].is_punctuator("(") || tokens[last].is_punctuator("[") || tokens[last].is_punctuator("{")
                   ? std::min(templates::bracket_end(tokens, last).value_or(to), to)
                   : last + 1;
    }
    const auto qualifier = [](const Token& token) {
        return token.is_identifier("const") || token.is_identifier("volatile");
    };
    for (std::size_t typed = from; typed + 1 < last; ++typed) {
        if (qualifier(tokens[typed])) {
            continue;
        }
        const Token& name = tokens[last - 1];
        if (name.kind == TokenKind::Identifier && !is_type_keyword(name) && !tokens[last - 2].is_punctuator("::")) {
            declared = name.text;
            --last;
        }
        break;
    }
    std::string type = spelled(tokens, from, last, names);
    names.push_back(declared);
    return type;
}

// Where the declaration whose declarator-id begins at `first` begins: after the
// `;`, the brace or the access specifier's `:` before it. Nothing where its
// tokens do not read as one.
std::optional<std::size_t> declaration_start(const std::vector<Token>& tokens, std::size_t first) {
    std::size_t at = first;
    while (at > 0) {
        const Token& before = tokens[at - 1];
        if (before.is_punctuator(";") || before.is_punctuator("{") || before.is_punctuator("}") ||
            before.is_punctuator(":")) {
            break;
        }
        if (before.is_punctuator(")") || before.is_punctuator("]")) {
            const std::optional<std::size_t> open = templates::bracket_start(tokens, at - 1, at - 1);
            if (!open.has_value()) {
                return std::nullopt;
            }
            at = *open;
            continue;
        }
        --at;
    }
    return at;
}

// The function definition whose declarator is named at `name` and whose
// declaration begins at `from`, past its template headers; nothing where what
// stands there is none, or is declared verified and so states its own contract.
std::optional<TemplateDefinition> definition_at(const TokenStream& stream, std::size_t from, std::size_t name) {
    const std::vector<Token>& tokens = stream.tokens();
    if (written_between(tokens, from, name, "verified")) {
        return std::nullopt;
    }
    const std::size_t open = declarator_parameters(tokens, name);
    if (open >= tokens.size() || !tokens[open].is_punctuator("(")) {
        return std::nullopt;
    }
    const std::size_t close = matching_parenthesis(tokens, open);
    if (close >= tokens.size()) {
        return std::nullopt;
    }
    const std::size_t suffix_end = skip_ordinary_declarator_suffix(tokens, close + 1);
    std::size_t body = suffix_end;
    if (body < tokens.size() && tokens[body].is_punctuator(":")) {
        body = mem_initializers_end(tokens, body + 1);
    }
    if (body >= tokens.size() || !tokens[body].is_punctuator("{")) {
        return std::nullopt;
    }
    TemplateDefinition definition;
    definition.function_name = declarator_name_text(tokens, name);
    std::size_t first = name;
    if (first > 0 && tokens[first - 1].is_punctuator("~")) {
        definition.function_name = "~" + definition.function_name;
        --first;
    }
    definition.class_name = qualifying_scope(tokens, first);
    definition.declaration_offset = tokens[from].span.offset;
    definition.body_open = tokens[body].span.end();
    definition.placeholders = placeholder_types(tokens, open + 1, close);
    if (!definition.placeholders.empty()) {
        definition.suffix = declarator_suffix(tokens, close, suffix_end);
        definition.signature = function_signature(tokens, open, suffix_end);
    }
    return definition;
}

} // namespace

std::string_view qualifying_scope(const std::vector<Token>& tokens, std::size_t first) {
    std::string_view scope;
    for (std::size_t at = qualified_name_start(tokens, first); at < first; ++at) {
        if (tokens[at].is_punctuator("<")) {
            at = templates::list_end(tokens, at).value_or(first) - 1;
        } else if (tokens[at].kind == TokenKind::Identifier) {
            scope = tokens[at].text;
        }
    }
    return scope;
}

std::string function_signature(const std::vector<Token>& tokens, std::size_t open, std::size_t suffix_end) {
    const std::size_t close = matching_parenthesis(tokens, open);
    std::string signature;
    std::vector<std::string_view> names;
    std::size_t begin = open + 1;
    std::size_t angles = 0;
    for (std::size_t index = begin; index < close; ++index) {
        const Token& token = tokens[index];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            index = templates::bracket_end(tokens, index).value_or(close) - 1;
        } else if (token.is_punctuator("<")) {
            ++angles;
        } else if (token.is_punctuator(">") && angles > 0) {
            --angles;
        } else if (token.is_punctuator(">>")) {
            angles = angles > 2 ? angles - 2 : 0;
        } else if (angles == 0 && token.is_punctuator(",")) {
            signature += spelled_type(tokens, begin, index, names) + ", ";
            begin = index + 1;
        }
    }
    signature += spelled_type(tokens, begin, close, names) + ") ";
    // A virt-specifier stands only in the class.
    for (std::size_t index = close + 1; index < suffix_end; ++index) {
        if (!tokens[index].is_identifier("override") && !tokens[index].is_identifier("final")) {
            signature += spelled(tokens, index, index + 1, names);
        }
    }
    return signature;
}

DeclaratorSuffix declarator_suffix(const std::vector<Token>& tokens, std::size_t close, std::size_t end) {
    DeclaratorSuffix suffix;
    suffix.end = tokens[end - 1].span.end();
    for (std::size_t index = close + 1; index < end; ++index) {
        if (tokens[index].is_punctuator("(")) {
            index = matching_parenthesis(tokens, index);
        } else if (tokens[index].is_identifier("requires") && templates::constraint_end(tokens, index).has_value()) {
            suffix.requires_end = tokens[index].span.end();
            break;
        }
    }
    return suffix;
}

// A template declared verified without a body has the probes of its contract
// instantiated by the body that defines it, so each definition a template
// header introduces is read here, and each one a parameter declared `auto` makes
// a template without one: its declarator's name, the class that name is
// qualified by, and where its body opens. Reading it claims nothing. A
// definition found for a declaration it does not define only names probes that
// declaration has no use for, and one not found leaves the contract
// uninstantiated, which elaboration refuses.
void Recognizer::find_template_definitions() {
    const auto defined_apart = [](const VerifiedFunction& declared) {
        return declared.body_open == 0 &&
               (declared.class_template || (declared.templated() && !declared.explicit_specialization));
    };
    if (std::ranges::none_of(syntax.verified_functions, defined_apart)) {
        return;
    }
    std::size_t read = 0; // the tokens before it belong to headers already read
    for (const std::size_t written : written_templates) {
        if (written < read) {
            continue;
        }
        // The last header is the function's own where it is itself a template;
        // any before it is of a class the function is a member of.
        std::size_t header = written;
        std::optional<std::size_t> end = templates::header_end(tokens, header);
        while (end.has_value() && *end < tokens.size() && tokens[*end].is_identifier("template")) {
            header = *end;
            end = templates::header_end(tokens, header);
        }
        // `template <>` introduces an explicit specialization, whose body is
        // not the template's.
        if (!end.has_value() || tokens[header + 2].is_punctuator(">")) {
            continue;
        }
        read = *end;
        const std::optional<std::size_t> name = find_declarator_name(tokens, *end - 1);
        if (!name.has_value()) {
            continue;
        }
        if (std::optional<TemplateDefinition> definition = definition_at(stream, *end, *name)) {
            definition->template_header =
                source::ByteSpan{tokens[header].span.offset, tokens[*end].span.offset - tokens[header].span.offset};
            syntax.template_definitions.push_back(std::move(*definition));
        }
    }

    // One written without a header is a template by its parameters alone, and
    // stands, like any definition apart from its declaration, in a namespace.
    const auto wanted = [&](std::size_t index) {
        return std::ranges::any_of(syntax.verified_functions, [&](const VerifiedFunction& declared) {
            return defined_apart(declared) && !declared.placeholders.empty() &&
                   declared.function_name.starts_with(tokens[index].text) &&
                   declared.function_name == declarator_name_text(tokens, index);
        });
    };
    if (std::ranges::none_of(syntax.verified_functions, [&](const VerifiedFunction& declared) {
            return defined_apart(declared) && !declared.placeholders.empty();
        })) {
        return;
    }
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("{") && scope_kind_before(tokens, index) != ScopeKind::Namespace) {
            const std::size_t close = matching_brace(tokens, index);
            if (close >= tokens.size()) {
                return;
            }
            index = close;
            continue;
        }
        if (tokens[index].kind != TokenKind::Identifier || !wanted(index)) {
            continue;
        }
        const std::optional<std::size_t> start = declaration_start(tokens, qualified_name_start(tokens, index));
        if (!start.has_value() || *start == index || tokens[*start].is_identifier("template")) {
            continue;
        }
        std::optional<TemplateDefinition> definition = definition_at(stream, *start, index);
        // One whose header ends in a `}` was read with it.
        const auto read_under_header = [&](const TemplateDefinition& other) {
            return definition.has_value() && other.body_open == definition->body_open;
        };
        if (definition.has_value() && !definition->placeholders.empty() &&
            std::ranges::none_of(syntax.template_definitions, read_under_header)) {
            syntax.template_definitions.push_back(std::move(*definition));
        }
    }
}

} // namespace detail::recognizer

} // namespace cppl::frontend
