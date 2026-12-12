#include "relevance.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <set>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// A variable, or one member of it: what a term reads that another may too.
struct Place {
    std::uint32_t variable = 0;
    std::optional<std::uint32_t> member;

    friend auto operator<=>(const Place&, const Place&) = default;
};

struct Mentions {
    std::set<Place> places;
    bool everything = false;
};

void collect(const k::Term& term, Mentions& mentions) {
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        mentions.places.insert(Place{variable->index.value, std::nullopt});
        return;
    }
    if (const auto* projection = std::get_if<k::Projection>(&term.node)) {
        if (const auto* subject = std::get_if<k::Var>(&projection->arguments.front().node)) {
            mentions.places.insert(Place{subject->index.value, projection->index});
            return;
        }
    }
    if (std::holds_alternative<k::Call>(term.node)) {
        mentions.everything = true;
    }
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const k::Term& argument : node.arguments) {
                    collect(argument, mentions);
                }
            }
        },
        term.node);
}

Mentions mentions_of(const k::Proposition& proposition) {
    Mentions mentions;
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        collect(equality->lhs, mentions);
        collect(equality->rhs, mentions);
    } else {
        mentions.everything = true;
    }
    return mentions;
}

// Whether two sets of places overlap: a whole variable overlaps each of its
// members.
bool shares(const std::set<Place>& lhs, const std::set<Place>& rhs) {
    return std::ranges::any_of(lhs, [&](const Place& place) {
        return std::ranges::any_of(rhs, [&](const Place& other) {
            return place.variable == other.variable &&
                   (!place.member || !other.member || *place.member == *other.member);
        });
    });
}

} // namespace

std::vector<bool> connected_facts(const std::vector<kernel::ArithmeticFact>& facts, const kernel::Proposition& goal) {
    Mentions reached = mentions_of(goal);
    if (reached.everything) {
        return std::vector<bool>(facts.size(), true);
    }
    std::vector<Mentions> stated;
    stated.reserve(facts.size());
    std::vector<bool> connected(facts.size(), false);
    for (std::size_t index = 0; index < facts.size(); ++index) {
        stated.push_back(mentions_of(facts[index].proposition));
        connected[index] = stated.back().everything;
    }
    for (bool progress = true; progress;) {
        progress = false;
        for (std::size_t index = 0; index < facts.size(); ++index) {
            if (!connected[index] && shares(stated[index].places, reached.places)) {
                connected[index] = true;
                reached.places.insert(stated[index].places.begin(), stated[index].places.end());
                progress = true;
            }
        }
    }
    return connected;
}

bool named_by(const kernel::Proposition& goal, const kernel::Term& term) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        return occurs(equality->lhs, term) || occurs(equality->rhs, term);
    }
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        return named_by(*conjunction->left, term) || named_by(*conjunction->right, term);
    }
    if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        return named_by(*disjunction->left, term) || named_by(*disjunction->right, term);
    }
    return false;
}

void variables_named(const kernel::Proposition& goal, std::set<std::uint32_t>& found) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        variables_of(equality->lhs, found);
        variables_of(equality->rhs, found);
    } else if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        variables_named(*conjunction->left, found);
        variables_named(*conjunction->right, found);
    } else if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        variables_named(*disjunction->left, found);
        variables_named(*disjunction->right, found);
    }
}

bool bridges(const kernel::Proposition& proposition, const kernel::Proposition& goal) {
    const auto* implication = std::get_if<k::Implies>(&proposition.node);
    const auto* equality = implication != nullptr ? std::get_if<k::Eq>(&implication->conclusion->node) : nullptr;
    return equality != nullptr && named_by(goal, equality->lhs) && named_by(goal, equality->rhs);
}

bool conditions_on(const kernel::Term& selection, const std::set<std::uint32_t>& named) {
    std::set<std::uint32_t> conditioned;
    variables_of(std::get<k::Prim>(selection.node).arguments[0], conditioned);
    return std::ranges::any_of(conditioned, [&](std::uint32_t variable) { return named.contains(variable); });
}

} // namespace cppl::automation
