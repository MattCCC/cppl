// Scope, mention, renaming and substitution of the kernel's terms and
// propositions, as the resource checker needs them (SPEC.md MEM-019, MEM-020).
// Terms bind nothing; a proposition's quantifiers bind one variable each, so
// under one a free variable i is index i + 1.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <expected>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

std::vector<kernel::Term>* children(kernel::Term& term) {
    if (auto* call = std::get_if<kernel::Call>(&term.node)) {
        return &call->arguments;
    }
    if (auto* primitive = std::get_if<kernel::Prim>(&term.node)) {
        return &primitive->arguments;
    }
    if (auto* projection = std::get_if<kernel::Projection>(&term.node)) {
        return &projection->arguments;
    }
    if (auto* element = std::get_if<kernel::Element>(&term.node)) {
        return &element->arguments;
    }
    if (auto* floating = std::get_if<kernel::FloatPrim>(&term.node)) {
        return &floating->arguments;
    }
    return nullptr; // a variable or a literal
}

const std::vector<kernel::Term>* children(const kernel::Term& term) {
    return children(const_cast<kernel::Term&>(term)); // NOLINT(cppcoreguidelines-pro-type-const-cast): read only
}

bool term_in_scope(const kernel::Term& term, std::uint32_t logical, std::uint32_t depth) {
    if (depth > kMaxDepth) {
        return false;
    }
    if (const auto* variable = std::get_if<kernel::Var>(&term.node)) {
        return variable->index.value < logical;
    }
    if (const auto* arguments = children(term)) {
        for (const auto& argument : *arguments) {
            if (!term_in_scope(argument, logical, depth + 1)) {
                return false;
            }
        }
    }
    return true;
}

// Each proposition former, as the walks below take it apart: its binder, if
// it has one, and its parts.
struct Parts {
    const kernel::Type* binder = nullptr;
    const kernel::Proposition* first = nullptr;
    const kernel::Proposition* second = nullptr;
};

Parts parts(const kernel::Proposition& proposition) {
    if (const auto* forall = std::get_if<kernel::Forall>(&proposition.node)) {
        return {&forall->binder, &*forall->body, nullptr};
    }
    if (const auto* exists = std::get_if<kernel::Exists>(&proposition.node)) {
        return {&exists->binder, &*exists->body, nullptr};
    }
    if (const auto* implies = std::get_if<kernel::Implies>(&proposition.node)) {
        return {nullptr, &*implies->premise, &*implies->conclusion};
    }
    if (const auto* both = std::get_if<kernel::And>(&proposition.node)) {
        return {nullptr, &*both->left, &*both->right};
    }
    if (const auto* either = std::get_if<kernel::Or>(&proposition.node)) {
        return {nullptr, &*either->left, &*either->right};
    }
    return {}; // an equation or falsity
}

bool proposition_in_scope(const kernel::Proposition& proposition, std::uint32_t logical, std::uint32_t depth) {
    if (depth > kMaxDepth) {
        return false;
    }
    if (const auto* equation = std::get_if<kernel::Eq>(&proposition.node)) {
        return term_in_scope(equation->lhs, logical, depth + 1) && term_in_scope(equation->rhs, logical, depth + 1);
    }
    const Parts part = parts(proposition);
    const std::uint32_t inner = part.binder != nullptr ? logical + 1 : logical;
    if (part.first != nullptr && !proposition_in_scope(*part.first, inner, depth + 1)) {
        return false;
    }
    return part.second == nullptr || proposition_in_scope(*part.second, inner, depth + 1);
}

bool term_mentions(const kernel::Term& term, std::uint32_t variable) {
    if (const auto* var = std::get_if<kernel::Var>(&term.node)) {
        return var->index.value == variable;
    }
    if (const auto* arguments = children(term)) {
        for (const auto& argument : *arguments) {
            if (term_mentions(argument, variable)) {
                return true;
            }
        }
    }
    return false;
}

bool proposition_mentions(const kernel::Proposition& proposition, std::uint32_t variable) {
    if (const auto* equation = std::get_if<kernel::Eq>(&proposition.node)) {
        return term_mentions(equation->lhs, variable) || term_mentions(equation->rhs, variable);
    }
    const Parts part = parts(proposition);
    const std::uint32_t inner = part.binder != nullptr ? variable + 1 : variable;
    return (part.first != nullptr && proposition_mentions(*part.first, inner)) ||
           (part.second != nullptr && proposition_mentions(*part.second, inner));
}

// Every free variable of `term` under `depth` binders, replaced by what
// `replace` gives for its index above them.
template <typename Replace> void map_free(kernel::Term& term, std::uint32_t depth, const Replace& replace) {
    if (auto* var = std::get_if<kernel::Var>(&term.node)) {
        if (var->index.value >= depth) {
            term = replace(var->index.value - depth, depth);
        }
        return;
    }
    if (auto* arguments = children(term)) {
        for (auto& argument : *arguments) {
            map_free(argument, depth, replace);
        }
    }
}

template <typename Replace>
kernel::Proposition map_free(const kernel::Proposition& proposition, std::uint32_t depth, const Replace& replace) {
    if (const auto* equation = std::get_if<kernel::Eq>(&proposition.node)) {
        kernel::Term lhs = equation->lhs;
        kernel::Term rhs = equation->rhs;
        map_free(lhs, depth, replace);
        map_free(rhs, depth, replace);
        return kernel::Proposition::equality(equation->type, std::move(lhs), std::move(rhs));
    }
    if (const auto* forall = std::get_if<kernel::Forall>(&proposition.node)) {
        return kernel::Proposition::for_all(forall->binder, map_free(*forall->body, depth + 1, replace));
    }
    if (const auto* exists = std::get_if<kernel::Exists>(&proposition.node)) {
        return kernel::Proposition::exists(exists->binder, map_free(*exists->body, depth + 1, replace));
    }
    if (const auto* implies = std::get_if<kernel::Implies>(&proposition.node)) {
        return kernel::Proposition::implication(map_free(*implies->premise, depth, replace),
                                                map_free(*implies->conclusion, depth, replace));
    }
    if (const auto* both = std::get_if<kernel::And>(&proposition.node)) {
        return kernel::Proposition::conjunction(map_free(*both->left, depth, replace),
                                                map_free(*both->right, depth, replace));
    }
    if (const auto* either = std::get_if<kernel::Or>(&proposition.node)) {
        return kernel::Proposition::disjunction(map_free(*either->left, depth, replace),
                                                map_free(*either->right, depth, replace));
    }
    return proposition; // falsity
}

kernel::Term renamed_variable(std::uint32_t index, std::uint32_t depth, const Renaming& renaming) {
    for (const auto& [from, to] : renaming) {
        if (from == index) {
            return kernel::Term::variable(kernel::VarIndex{to + depth});
        }
    }
    return kernel::Term::variable(kernel::VarIndex{index + depth});
}

// Out of range only where a caller skipped `in_scope`: the variable is then
// left as it stands, never read past `sigma`.
kernel::Term substituted_variable(std::uint32_t index, std::uint32_t depth, std::span<const kernel::Term> sigma) {
    if (index >= sigma.size()) {
        return kernel::Term::variable(kernel::VarIndex{index + depth});
    }
    return depth == 0 ? sigma[index] : kernel::shift(sigma[index], depth);
}

} // namespace

std::unexpected<std::string> refuse(std::string_view rule, std::string_view what) {
    std::string message(rule);
    message += ": ";
    message += what;
    return std::unexpected(std::move(message));
}

bool in_scope(const kernel::Term& term, std::uint32_t logical) {
    return term_in_scope(term, logical, 0);
}

bool in_scope(const kernel::Proposition& proposition, std::uint32_t logical) {
    return proposition_in_scope(proposition, logical, 0);
}

bool mentions(const kernel::Term& term, std::uint32_t variable) {
    return term_mentions(term, variable);
}

bool mentions(const kernel::Proposition& proposition, std::uint32_t variable) {
    return proposition_mentions(proposition, variable);
}

kernel::Term rename(const kernel::Term& term, const Renaming& renaming) {
    kernel::Term result = term;
    map_free(result, 0,
             [&](std::uint32_t index, std::uint32_t depth) { return renamed_variable(index, depth, renaming); });
    return result;
}

kernel::Proposition rename(const kernel::Proposition& proposition, const Renaming& renaming) {
    return map_free(proposition, 0,
                    [&](std::uint32_t index, std::uint32_t depth) { return renamed_variable(index, depth, renaming); });
}

kernel::Term substitute(const kernel::Term& term, std::span<const kernel::Term> sigma) {
    kernel::Term result = term;
    map_free(result, 0,
             [&](std::uint32_t index, std::uint32_t depth) { return substituted_variable(index, depth, sigma); });
    return result;
}

kernel::Proposition substitute(const kernel::Proposition& proposition, std::span<const kernel::Term> sigma) {
    return map_free(proposition, 0, [&](std::uint32_t index, std::uint32_t depth) {
        return substituted_variable(index, depth, sigma);
    });
}

} // namespace cppl::resource::detail
