#include "namespaces.hpp"

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::frontend::detail {

namespace {

// Whether the namespace `declared` is the one `names` spells from the
// namespace `around`: each name in turn, with any unnamed or inline namespace
// between them left out, as C++ lets it be (C++ [namespace.qual]).
bool spells(std::span<const NamespaceStep> declared, std::span<const NamespaceStep> around,
            const std::vector<std::string_view>& names) {
    if (declared.size() < around.size() || !std::ranges::equal(around, declared.first(around.size()))) {
        return false;
    }
    std::size_t next = 0;
    for (const NamespaceStep& step : declared.subspan(around.size())) {
        if (next < names.size() && step.name == names[next]) {
            ++next;
        } else if (!step.transparent) {
            return false;
        }
    }
    return next == names.size();
}

} // namespace

// The namespaces `{` at `brace` opens, outermost first, or nothing when it opens
// any other scope. Read back to the `;`, `{` or `}` before it, as the
// recognizer classifies a scope: `namespace a::inline b {` opens `a` and the
// inline `b`, `inline namespace v {` the inline `v`, `namespace {` an unnamed
// one, and an attribute names none of them.
std::optional<std::vector<NamespaceStep>> namespace_opened(const std::vector<Token>& tokens, std::size_t brace) {
    std::size_t begin = brace;
    while (begin > 0 && !tokens[begin - 1].is_punctuator(";") && !tokens[begin - 1].is_punctuator("{") &&
           !tokens[begin - 1].is_punctuator("}")) {
        --begin;
    }
    std::size_t keyword = begin;
    while (keyword < brace && !tokens[keyword].is_identifier("namespace")) {
        ++keyword;
    }
    if (keyword == brace) {
        return std::nullopt;
    }
    bool inline_next = keyword > begin && tokens[keyword - 1].is_identifier("inline");
    std::vector<NamespaceStep> steps;
    int attribute = 0;
    for (std::size_t index = keyword + 1; index < brace; ++index) {
        const Token& token = tokens[index];
        if (token.is_punctuator("[")) {
            ++attribute;
            continue;
        }
        if (token.is_punctuator("]")) {
            --attribute;
            continue;
        }
        if (attribute != 0 || token.kind != TokenKind::Identifier) {
            continue;
        }
        if (token.text == "inline") {
            inline_next = true;
            continue;
        }
        steps.push_back(NamespaceStep{std::string(token.text), inline_next});
        inline_next = false;
    }
    if (steps.empty()) {
        steps.push_back(NamespaceStep{std::string{}, true});
    }
    return steps;
}

std::vector<NamespaceStep> namespace_path(const Syntax& syntax, std::size_t offset) {
    // Namespaces nest, so the last one opened around the offset is innermost.
    for (const NamespaceScope& scope : std::views::reverse(syntax.namespaces)) {
        if (scope.body.offset <= offset && offset < scope.body.end()) {
            return scope.path;
        }
    }
    return {};
}

std::optional<std::size_t> indexed_family(const Syntax& syntax, const std::vector<std::string_view>& qualifier,
                                          bool global, std::string_view name, std::size_t offset) {
    std::vector<std::size_t> named;
    for (std::size_t index = 0; index < syntax.refinement_types.size(); ++index) {
        const RefinementType& family = syntax.refinement_types[index];
        if (family.indexed && family.name == name && family.range.span.offset < offset) {
            named.push_back(index);
        }
    }
    if (named.size() < 2) {
        return named.empty() ? std::nullopt : std::optional(named.front());
    }
    const std::vector<NamespaceStep> path = global ? std::vector<NamespaceStep>{} : namespace_path(syntax, offset);
    for (std::size_t around = path.size() + 1; around > 0; --around) {
        std::optional<std::size_t> selected;
        for (const std::size_t index : named) {
            const std::vector<NamespaceStep> declared =
                namespace_path(syntax, syntax.refinement_types[index].range.span.offset);
            if (!spells(declared, std::span(path).first(around - 1), qualifier)) {
                continue;
            }
            if (selected.has_value()) {
                return std::nullopt;
            }
            selected = index;
        }
        if (selected.has_value()) {
            return selected;
        }
    }
    return std::nullopt;
}

} // namespace cppl::frontend::detail
