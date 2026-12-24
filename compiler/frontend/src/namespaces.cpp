#include "namespaces.hpp"

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "recognizer_state.hpp"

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

static std::optional<std::size_t> refinement_candidate(const Syntax& syntax,
                                                       const std::vector<std::string_view>& qualifier, bool global,
                                                       std::string_view name, std::size_t offset, bool indexed_only) {
    std::vector<std::size_t> named;
    for (std::size_t index = 0; index < syntax.refinement_types.size(); ++index) {
        const RefinementType& family = syntax.refinement_types[index];
        if ((!indexed_only || family.indexed) && family.name == name && family.range.span.offset < offset) {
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

std::optional<std::size_t> indexed_family(const Syntax& syntax, const std::vector<std::string_view>& qualifier,
                                          bool global, std::string_view name, std::size_t offset) {
    return refinement_candidate(syntax, qualifier, global, name, offset, true);
}

std::optional<std::size_t> validation_candidate(const Syntax& syntax, std::string_view name, std::size_t offset) {
    // An indexed declaration can hide an outer ordinary refinement. Select
    // it first so RUNTIMECHECK-020 refuses the application at its own site.
    return refinement_candidate(syntax, {}, false, name, offset, false);
}

} // namespace cppl::frontend::detail

namespace cppl::frontend {

std::vector<NamespaceStep> namespace_path(const Syntax& syntax, std::size_t offset) {
    // Namespaces nest, so the last one opened around the offset is innermost.
    for (const NamespaceScope& scope : std::views::reverse(syntax.namespaces)) {
        if (scope.body.offset <= offset && offset < scope.body.end()) {
            return scope.path;
        }
    }
    return {};
}

bool sees(const std::vector<NamespaceStep>& path, const std::vector<NamespaceStep>& other) {
    const auto parted = std::ranges::mismatch(path, other, {}, &NamespaceStep::name, &NamespaceStep::name);
    return std::all_of(parted.in2, other.end(), [](const NamespaceStep& step) { return step.transparent; });
}

bool keeps_namespace_scope(const std::vector<Token>& tokens, std::size_t brace) {
    return detail::recognizer::scope_kind_before(tokens, brace) == detail::recognizer::ScopeKind::Namespace;
}

std::string proof_identity(const Syntax& syntax, const ProofDeclaration& proof) {
    std::string result;
    for (const NamespaceStep& step : namespace_path(syntax, proof.name_span.offset)) {
        result += step.name + "::";
    }
    if (proof.owner) {
        result += "#" + std::to_string(proof.owner->body) + "::";
    }
    return result + proof.name;
}

EvidenceCandidates evidence_candidates(const Syntax& syntax, const ProofStatement& use,
                                       const std::optional<ClassScope>& owner) {
    const bool qualified = !use.evidence_scope.empty();
    const bool global = qualified && use.evidence_scope.front().empty();
    std::vector<std::string_view> names;
    for (const auto& step : use.evidence_scope) {
        if (!step.empty()) {
            names.emplace_back(step);
        }
    }
    const auto here = namespace_path(syntax, use.reference_span.offset);
    EvidenceCandidates found;
    // A member proof requires the object of its actual class. Keep an
    // inaccessible member only to explain a missing receiver.
    for (std::size_t i = 0; i < syntax.proofs.size(); ++i) {
        const auto& proof = syntax.proofs[i];
        if (proof.name != use.reference || !proof.owner) {
            continue;
        }
        if (owner && owner->body == proof.owner->body &&
            (!qualified || (!global && names.size() == 1 && names.front() == owner->name))) {
            found.proofs.push_back(i);
        } else if (!qualified) {
            found.foreign_member = i;
        }
    }
    for (std::size_t i = 0; i < syntax.laws.size(); ++i) {
        const auto& law = syntax.laws[i];
        if (law.name == use.reference && !qualified) {
            if (owner && law.owner && owner->body == law.owner->body) {
                found.laws.push_back(i);
            } else {
                ++found.hidden_laws;
            }
        }
    }
    if (!found.proofs.empty() || !found.laws.empty()) {
        return found;
    }

    // Search a whole scope at once. In particular a nearer trusted premise
    // cannot be bypassed by finding a proof in an enclosing namespace.
    for (std::size_t depth = global ? 1 : here.size() + 1; depth != 0; --depth) {
        const auto around = std::span(here).first(depth - 1);
        for (std::size_t i = 0; i < syntax.proofs.size(); ++i) {
            const auto& proof = syntax.proofs[i];
            if (proof.name == use.reference && !proof.owner && !(qualified && proof.inline_law) &&
                detail::spells(namespace_path(syntax, proof.name_span.offset), around, names)) {
                found.proofs.push_back(i);
            }
        }
        // Qualified references name proofs only (SPEC.md LAW-008).
        for (std::size_t i = 0; !qualified && i < syntax.laws.size(); ++i) {
            const auto& law = syntax.laws[i];
            if (law.name == use.reference && !law.owner &&
                detail::spells(namespace_path(syntax, law.name_span.offset), around, names)) {
                found.laws.push_back(i);
            }
        }
        if (!found.proofs.empty() || !found.laws.empty()) {
            break;
        }
        // A nearer namespace hides an outer namesake even if it has no
        // matching proof. Include intermediate namespaces in a::b definitions.
        if (!names.empty() && std::ranges::any_of(syntax.namespaces, [&](const NamespaceScope& scope) {
                const auto path = std::span(scope.path);
                if (path.size() <= around.size() || !std::ranges::equal(around, path.first(around.size()))) {
                    return false;
                }
                for (const auto& step : path.subspan(around.size())) {
                    if (step.name == names.front()) {
                        return true;
                    }
                    if (!step.transparent) {
                        break;
                    }
                }
                return false;
            })) {
            break;
        }
    }
    return found;
}

} // namespace cppl::frontend
