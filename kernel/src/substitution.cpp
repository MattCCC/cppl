#include "cppl/kernel/substitution.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/term_rebuild.hpp"

#include <cstdint>
#include <limits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

namespace {

std::uint32_t checked_index_add(std::uint32_t index, std::uint32_t amount) {
    if (amount > std::numeric_limits<std::uint32_t>::max() - index) {
        throw SubstitutionOverflow{};
    }
    return index + amount;
}

} // namespace

Term shift(const Term& term, std::uint32_t amount, std::uint32_t cutoff) {
    if (amount == 0) {
        return term;
    }

    if (const auto* variable = std::get_if<Var>(&term.node)) {
        if (variable->index.value < cutoff) {
            return term;
        }
        return Term::variable(VarIndex{checked_index_add(variable->index.value, amount)});
    }

    if (const auto* call = std::get_if<Call>(&term.node)) {
        std::vector<Term> arguments;
        arguments.reserve(call->arguments.size());
        for (const Term& argument : call->arguments) {
            arguments.push_back(shift(argument, amount, cutoff));
        }
        return Term::call(call->callee, std::move(arguments));
    }

    if (const auto* primitive = std::get_if<Prim>(&term.node)) {
        std::vector<Term> arguments;
        arguments.reserve(primitive->arguments.size());
        for (const Term& argument : primitive->arguments) {
            arguments.push_back(shift(argument, amount, cutoff));
        }
        // Named before the call that moves `arguments`: at most one argument
        // expression then does more than name an object, so the order in which
        // the argument expressions are evaluated decides nothing.
        const PrimOp& op = primitive->op;
        return Term::primitive(op, primitive->type, std::move(arguments));
    }

    if (const auto* projection = std::get_if<Projection>(&term.node)) {
        auto result = detail::empty_term_node(*projection);
        result.arguments.reserve(projection->arguments.size());
        for (const auto& child : projection->arguments)
            result.arguments.push_back(shift(child, amount, cutoff));
        return Term{std::move(result)};
    }

    if (const auto* element = std::get_if<Element>(&term.node)) {
        auto result = detail::empty_term_node(*element);
        result.arguments.reserve(element->arguments.size());
        for (const auto& child : element->arguments)
            result.arguments.push_back(shift(child, amount, cutoff));
        return Term{std::move(result)};
    }

    if (const auto* primitive = std::get_if<FloatPrim>(&term.node)) {
        auto result = detail::empty_term_node(*primitive);
        result.arguments.reserve(primitive->arguments.size());
        for (const auto& child : primitive->arguments)
            result.arguments.push_back(shift(child, amount, cutoff));
        return Term{std::move(result)};
    }

    // A literal, integer or float, denotes the same value under any binder.
    return term;
}

Proposition shift(const Proposition& proposition, std::uint32_t amount, std::uint32_t cutoff) {
    if (amount == 0) {
        return proposition;
    }

    if (const auto* quantified = std::get_if<Forall>(&proposition.node)) {
        return Proposition::for_all(quantified->binder, shift(*quantified->body, amount, checked_index_add(cutoff, 1)));
    }

    if (const auto* implication = std::get_if<Implies>(&proposition.node)) {
        return Proposition::implication(shift(*implication->premise, amount, cutoff),
                                        shift(*implication->conclusion, amount, cutoff));
    }

    if (const auto* conjunction = std::get_if<And>(&proposition.node)) {
        return Proposition::conjunction(shift(*conjunction->left, amount, cutoff),
                                        shift(*conjunction->right, amount, cutoff));
    }

    if (const auto* disjunction = std::get_if<Or>(&proposition.node)) {
        return Proposition::disjunction(shift(*disjunction->left, amount, cutoff),
                                        shift(*disjunction->right, amount, cutoff));
    }

    if (std::holds_alternative<Falsity>(proposition.node)) {
        return proposition; // it mentions no variable
    }

    if (const auto* existential = std::get_if<Exists>(&proposition.node)) {
        return Proposition::exists(existential->binder,
                                   shift(*existential->body, amount, checked_index_add(cutoff, 1)));
    }

    const auto& equality = std::get<Eq>(proposition.node);
    return Proposition::equality(equality.type, shift(equality.lhs, amount, cutoff),
                                 shift(equality.rhs, amount, cutoff));
}

Term instantiate(const Term& body, const Term& argument, std::uint32_t depth) {
    if (const auto* variable = std::get_if<Var>(&body.node)) {
        if (variable->index.value == depth) {
            return shift(argument, depth, 0);
        }
        if (variable->index.value > depth) {
            return Term::variable(VarIndex{variable->index.value - 1});
        }
        return body;
    }

    if (const auto* call = std::get_if<Call>(&body.node)) {
        std::vector<Term> arguments;
        arguments.reserve(call->arguments.size());
        for (const Term& nested : call->arguments) {
            arguments.push_back(instantiate(nested, argument, depth));
        }
        return Term::call(call->callee, std::move(arguments));
    }

    if (const auto* primitive = std::get_if<Prim>(&body.node)) {
        std::vector<Term> arguments;
        arguments.reserve(primitive->arguments.size());
        for (const Term& nested : primitive->arguments) {
            arguments.push_back(instantiate(nested, argument, depth));
        }
        // Named before the call, as in `shift`.
        const PrimOp& op = primitive->op;
        return Term::primitive(op, primitive->type, std::move(arguments));
    }

    if (const auto* projection = std::get_if<Projection>(&body.node)) {
        auto result = detail::empty_term_node(*projection);
        result.arguments.reserve(projection->arguments.size());
        for (const auto& child : projection->arguments)
            result.arguments.push_back(instantiate(child, argument, depth));
        return Term{std::move(result)};
    }

    if (const auto* element = std::get_if<Element>(&body.node)) {
        auto result = detail::empty_term_node(*element);
        result.arguments.reserve(element->arguments.size());
        for (const auto& child : element->arguments)
            result.arguments.push_back(instantiate(child, argument, depth));
        return Term{std::move(result)};
    }

    if (const auto* primitive = std::get_if<FloatPrim>(&body.node)) {
        auto result = detail::empty_term_node(*primitive);
        result.arguments.reserve(primitive->arguments.size());
        for (const auto& child : primitive->arguments)
            result.arguments.push_back(instantiate(child, argument, depth));
        return Term{std::move(result)};
    }

    return body;
}

Proposition instantiate(const Proposition& body, const Term& argument, std::uint32_t depth) {
    if (const auto* quantified = std::get_if<Forall>(&body.node)) {
        return Proposition::for_all(quantified->binder,
                                    instantiate(*quantified->body, argument, checked_index_add(depth, 1)));
    }

    if (const auto* implication = std::get_if<Implies>(&body.node)) {
        return Proposition::implication(instantiate(*implication->premise, argument, depth),
                                        instantiate(*implication->conclusion, argument, depth));
    }

    if (const auto* conjunction = std::get_if<And>(&body.node)) {
        return Proposition::conjunction(instantiate(*conjunction->left, argument, depth),
                                        instantiate(*conjunction->right, argument, depth));
    }

    if (const auto* disjunction = std::get_if<Or>(&body.node)) {
        return Proposition::disjunction(instantiate(*disjunction->left, argument, depth),
                                        instantiate(*disjunction->right, argument, depth));
    }

    if (std::holds_alternative<Falsity>(body.node)) {
        return body;
    }

    if (const auto* existential = std::get_if<Exists>(&body.node)) {
        return Proposition::exists(existential->binder,
                                   instantiate(*existential->body, argument, checked_index_add(depth, 1)));
    }

    const auto& equality = std::get<Eq>(body.node);
    return Proposition::equality(equality.type, instantiate(equality.lhs, argument, depth),
                                 instantiate(equality.rhs, argument, depth));
}

} // namespace cppl::kernel
