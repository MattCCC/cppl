// SPEC: SCHEMA-063, SCHEMA-089, SCHEMA-090, CASE-004, CASE-006
// `induction` in the body of a mathematical Law (RFC 0066). The goal and the
// facts about the subject become one motive. The two arms prove it at the
// base and from a value to its successor, and the reader's `induction` edge
// gives the motive for every value. The edge checks that the two claims
// are exactly these instances; nothing else is assumed.
#include "cppl/frontend/syntax.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <ranges>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::proof {
namespace {
using detail::check;

// Whether a typed proposition reads the binder at `slot`.
bool refers(const N& n, std::size_t slot) {
    return (n.tag == "ref" && n.slot == slot) ||
           std::ranges::any_of(n.parts, [&](const N& part) { return refers(part, slot); });
}

// The motive at one value: the facts about the subject, then the goal.
struct Instance {
    std::vector<const Node*> facts;
    const Node* goal{};
};
} // namespace

std::size_t Body::induction(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                            const frontend::ProofStatement& statement, const source::SourceRange& part,
                            const source::SourceRange& range) {
    const auto& name = statement.reference;
    if (reaches(*frame.goal, {Node{Form::Name, name, law.line}}))
        open(frame, steps);
    const auto binder = std::ranges::find_if(frame.binders, [&](const Node* b) { return b->text == name; });
    check(binder != frame.binders.end() &&
              std::ranges::none_of(definitions, [&](const auto& definition) { return definition.first == name; }),
          law, "'induction' takes a variable in scope, and '" + name + "' is none");
    const auto slot = static_cast<std::size_t>(binder - frame.binders.begin());
    const Node& type = (**binder)[0];
    const bool natural = type.form == Form::Type && type.text == "@N";
    const Node* chain = nullptr;
    const Node* enumeration = nullptr;
    if (type.form == Form::Name && laws.inductives.contains(type.text)) {
        const auto& declaration = *laws.inductives.at(type.text).second;
        if (declaration.parts.size() == 2 && declaration[0].parts.empty() && !declaration[1].parts.empty())
            chain = &declaration;
        // SCHEMA-007. The cases the automation supplies (no keyword is
        // written, TypedLaws::automatic) also split an enumeration.
        else if (statement.keyword.length == 0 &&
                 std::ranges::all_of(declaration.parts, [](const Node& c) { return c.parts.empty(); }))
            enumeration = &declaration;
    }
    check(natural || chain != nullptr || enumeration != nullptr, law,
          "'induction' takes a variable of a chain inductive type or of @N, and '" + name + "' is neither");
    for (auto later = binder + 1; later != frame.binders.end(); ++later)
        check(!uses((**later)[0], name), law,
              "'induction " + name + "' generalises no binder, and the type of '" + (*later)->text + "' reads it");
    // SCHEMA-090. Every fact about the subject is supposed again at each value.
    // A binding that inferred its proposition is read in its written form
    // (SCHEMA-092).
    std::vector<std::pair<std::size_t, const Node*>> facts;
    for (std::size_t i = 0; i < frame.premises.size(); ++i) {
        const auto& premise = frame.premises[i];
        // Unnamed facts (an arm's case, an earlier arm's claim) keep
        // holding of the subject as it is.
        const bool about = !premise.name.empty() &&
                           (premise.proposition ? uses(*premise.proposition, name)
                                                : premise.established != nullptr && refers(*premise.established, slot));
        if (!about)
            continue;
        const auto* proposition = premise.proposition;
        if (!proposition && readable.contains(premise.established))
            proposition = readable.at(premise.established);
        check(proposition != nullptr, law,
              "the fact '" + premise.name + "' states an inferred proposition about '" + name +
                  "': write it, as in 'let " + premise.name + " : P = ...;'");
        facts.emplace_back(i, proposition);
    }
    const auto at = [&](const Node& value) {
        Instance result;
        for (const auto& fact : facts)
            result.facts.push_back(&keep(unfolded(*fact.second, name, value, renamings)));
        result.goal = &keep(unfolded(*frame.goal, name, value, renamings));
        return result;
    };
    const auto motive = [](const Instance& instance) {
        Node body = *instance.goal;
        for (const auto* fact : std::views::reverse(instance.facts))
            body = joined("==>", *fact, std::move(body));
        return body;
    };
    const auto single = [&](const std::string& variable) {
        Node bind{Form::Binder, variable, law.line};
        bind.add(type);
        Node list{Form::List, "", law.line};
        list.add(std::move(bind));
        return list;
    };
    if (enumeration != nullptr) {
        // Each case is proven at its constructor, where a match on the
        // subject reduces; the reader's split on the subject then finds the
        // goal of each case among the premises.
        for (const auto& constructor : enumeration->parts) {
            auto claim = frame;
            claim.goal = &keep(motive(at(Node{Form::Name, constructor.text, law.line})));
            steps.push_back(lemma(proven(claim, part)));
            frame.premises.push_back({{}, claim.goal});
        }
        laws.scalar_matches = false;
        try {
            const auto position = proven(frame, part);
            laws.scalar_matches = true;
            return finish(declared, std::move(steps), position, range);
        } catch (...) {
            laws.scalar_matches = true;
            throw;
        }
    }
    const auto zero = natural ? parse_argument("@N(0)") : Node{Form::Name, (*chain)[0].text, law.line};
    const auto successor = [&](const Node& value) {
        if (natural)
            return joined("+", value, parse_argument("@N(1)"));
        Node arguments{Form::List, "", law.line};
        arguments.add(value);
        Node result{Form::Apply, (*chain)[1].text, law.line};
        result.add(std::move(arguments));
        return result;
    };
    // CASE-004. Each label has exactly one arm; the short form has none.
    const std::array<std::string, 2> labels{natural ? "zero" : (*chain)[0].text,
                                            natural ? "successor" : (*chain)[1].text};
    std::array<const frontend::ProofArm*, 2> arms{};
    for (const auto& arm : statement.arms) {
        location = arm.location;
        const auto found = std::ranges::find(labels, arm.spelling);
        check(found != labels.end(), law,
              "'" + arm.spelling + "' is not a case of an induction over '" + type.text + "'");
        auto& taken = arms.at(static_cast<std::size_t>(found - labels.begin()));
        check(taken == nullptr, law, "the case '" + arm.spelling + "' is covered twice");
        taken = &arm;
    }
    location = statement.location;
    if (!statement.arms.empty())
        for (std::size_t k = 0; k < 2; ++k)
            check(arms.at(k) != nullptr, law, "the case '" + labels.at(k) + "' has no arm");
    for (std::size_t k = 0; k < 2; ++k)
        if (arms.at(k) != nullptr) {
            location = arms.at(k)->location;
            check(arms.at(k)->binders.size() == k, law,
                  "the case '" + labels.at(k) + "' binds " + (k ? "one name" : "no name"));
        }
    // The arm's own facts take the names of the facts they restate; the
    // facts about the subject itself stay in scope unnamed.
    const auto proved = [&](const Sequent& claim, Sequent inner, std::vector<N> opened, const Node& value,
                            const frontend::ProofArm* arm) {
        for (const auto& [i, proposition] : facts) {
            opened.push_back(N{"intro"});
            inner.premises.push_back({frame.premises[i].name, &(*inner.goal)[0]});
            inner.premises[i].name.clear();
            inner.goal = &(*inner.goal)[1];
        }
        Definitions names;
        names.emplace_back(name, value);
        const source::SourceRange within{arm->location, arm->span};
        return proceed(claim, std::move(inner), std::move(opened), arm->statements, within, std::move(names));
    };
    auto base = frame;
    base.goal = &keep(motive(at(zero)));
    const auto first = arms[0] ? proved(base, base, {}, zero, arms[0]) : proven(base, part);
    auto after = frame;
    after.premises.push_back({{}, base.goal});
    const auto variable = arms[1] ? arms[1]->binders.front() : "k'" + std::to_string(++renamings);
    location = arms[1] ? arms[1]->location : statement.location;
    fresh(after, variable);
    const Node value{Form::Name, variable, law.line};
    auto step = after;
    step.goal = &keep(bound(Form::Forall, "forall", single(variable),
                            joined("==>", motive(at(value)), motive(at(successor(value))))));
    std::size_t second = 0;
    if (arms[1]) {
        auto inner = step;
        std::vector<N> opened;
        introduce(inner, (*step.goal)[0][0], opened);
        inner.goal = &(*step.goal)[1];
        // SCHEMA-090. The hypothesis: the motive at the predecessor.
        opened.push_back(N{"intro"});
        inner.premises.push_back({{}, &(*inner.goal)[0]});
        inner.goal = &(*inner.goal)[1];
        second = proved(step, std::move(inner), std::move(opened), successor(value), arms[1]);
    } else
        second = proven(step, part);
    location = statement.location;
    const auto other = "x'" + std::to_string(++renamings);
    auto every = frame;
    every.goal = &keep(bound(Form::Forall, "forall", single(other), motive(at(Node{Form::Name, other, law.line}))));
    const TypedLaws::Terminal edge{"induction"};
    steps.push_back(lemma(laws.conclude(law, every, {lemma(first), lemma(second)}, part, obligations, &edge)));
    frame.premises.push_back({{}, every.goal});
    return finish(declared, std::move(steps), proven(frame, part), range);
}
} // namespace cppl::driver::math::proof
