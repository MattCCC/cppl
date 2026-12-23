// SPEC: SCHEMA-097
// The selection of facts. A claim that the automation does not prove as it
// stands is claimed over those of its facts that the scalar
// representation states: a fact as it stands, or a universally quantified
// fact by its instances at the variables in scope. The claim as written is
// then that claim at its own variables, after each selected instance was
// claimed from its fact. The reader and the kernel check every one of these
// claims as they check any other; nothing here decides validity.
#include "cppl/artifact/evidence.hpp"
#include "cppl/source/location.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::proof {
namespace {
// How many instances of one universally quantified fact are candidates.
constexpr std::size_t kInstances = 16;

// An instance of a universally quantified fact: the terms in place of its
// leading binders, and what the fact states at them as the reader reads it.
struct Instance {
    std::vector<N> terms;
    N stated;
};

// The instances of a fact: every leading binder at a variable in scope of
// its domain, the last introduced first, then at zero for a natural or an
// integer domain. Each level keeps the first `kInstances`, which bounds the
// work by the number of leading binders.
std::vector<Instance> instances(const N& fact, const std::vector<N>& context) {
    const auto quantified = [](const Instance& instance) {
        return instance.stated.tag == "all" && instance.stated.parts.size() == 2;
    };
    std::vector<Instance> found{{{}, fact}};
    while (std::ranges::any_of(found, quantified)) {
        std::vector<Instance> next;
        const auto keep = [&](Instance instance) {
            if (next.size() < kInstances)
                next.push_back(std::move(instance));
        };
        for (auto& partial : found) {
            if (next.size() >= kInstances)
                break;
            if (!quantified(partial)) {
                keep(std::move(partial));
                continue;
            }
            const auto& domain = partial.stated.parts[0];
            const auto at = [&](N term) {
                auto body = artifact::rebase_schema(partial.stated.parts[1], context.size(), context.size(), &term);
                if (!body)
                    return;
                auto terms = partial.terms;
                terms.push_back(std::move(term));
                keep({std::move(terms), std::move(*body)});
            };
            for (std::size_t i = context.size(); i-- > 0;)
                if (context[i] == domain)
                    at(N{"ref", i});
            if (domain.tag == "natural")
                at(N{"nat_lit"});
            else if (domain.tag == "integer")
                at(N{"int_lit"});
        }
        found = std::move(next);
    }
    return found;
}

// The selection of the facts of `declared` and its claims, or ProofFailure.
std::size_t claim(Body& body, const Sequent& declared, const source::SourceRange& range) {
    auto& laws = body.laws;
    auto frame = declared;
    std::vector<N> steps;
    // SCHEMA-071. The binders and the antecedents of the goal come first, so
    // that every fact is a premise and every variable is in scope. An
    // antecedent is a named fact, as `assume` makes it, under a name that no
    // source can write: a read that it guarded names it (SCHEMA-076).
    while (frame.goal != nullptr) {
        if (frame.goal->form == Form::Forall) {
            body.open(frame, steps);
            continue;
        }
        const auto split = body.antecedent(*frame.goal);
        if (!split)
            break;
        steps.push_back(N{"intro"});
        frame.premises.push_back({"antecedent " + std::to_string(frame.premises.size()), split->first});
        frame.goal = split->second;
    }
    const auto stated = [&](const Sequent& sequent) {
        try {
            return laws.observable(sequent);
        } catch (const Error&) {
            return false;
        }
    };
    const auto reading = body.read(frame, {});
    const auto& context = reading.statement.parts.at(0).parts;
    // The premises of the frame, and of the selection, as the reader reads
    // them, and whether the selection differs from the frame.
    auto facts = reading.statement.parts.at(1);
    N listed{"given"};
    bool reduced = false;
    auto chosen = frame;
    chosen.premises.clear();
    const auto offer = [&](Premise premise, const N& fact) {
        chosen.premises.push_back(std::move(premise));
        if (stated(chosen)) {
            listed.parts.push_back(fact);
            return true;
        }
        chosen.premises.pop_back();
        reduced = true;
        return false;
    };
    // The facts that are not universally quantified come first, without the
    // goal: a read of the goal may name one of them (SCHEMA-077).
    chosen.goal = nullptr;
    chosen.established = nullptr;
    const auto count = frame.premises.size();
    for (std::size_t i = 0; i < count; ++i)
        if (facts.parts.at(i).tag != "all")
            offer(frame.premises[i], facts.parts[i]);
    // A goal without a scalar reading beside them has none beside any fact.
    chosen.goal = frame.goal;
    chosen.established = frame.established;
    if (!stated(chosen))
        throw ProofFailure("typed Law is not proven");
    // The selected instances, each with the premise it is an instance of.
    std::vector<std::pair<std::size_t, Instance>> used;
    for (std::size_t i = 0; i < count; ++i) {
        if (facts.parts[i].tag != "all" || offer(frame.premises[i], facts.parts[i]))
            continue;
        for (auto& instance : instances(facts.parts[i], context)) {
            // SCHEMA-077. A read in the instance names the selected fact
            // that states its condition; the reader refuses any other read.
            body.established.push_back(body.restated(listed, chosen.premises, instance.stated));
            if (offer({{}, nullptr, &body.established.back(), frame.binders.size()}, instance.stated))
                used.emplace_back(i, std::move(instance));
        }
    }
    if (!reduced)
        throw ProofFailure("typed Law is not proven");
    // The claim over the selection.
    const auto owed = body.obligations.size();
    const auto lemma = laws.emit(body.law, chosen, nullptr, false, range, body.obligations);
    if (!lemma)
        throw ProofFailure("typed Law is not proven");
    // SCHEMA-091. Each selected instance is claimed from its fact and is a
    // premise from then on.
    for (auto& [index, instance] : used) {
        body.established.push_back(body.restated(facts, frame.premises, instance.stated));
        auto stands = frame;
        stands.goal = nullptr;
        stands.established = &body.established.back();
        const TypedLaws::Terminal edge{"instance", index, {}, std::move(instance.terms)};
        steps.push_back(body.lemma(laws.conclude(body.law, stands, {}, range, body.obligations, &edge)));
        frame.premises.push_back({{}, nullptr, &body.established.back(), frame.binders.size()});
        facts.parts.push_back(std::move(instance.stated));
    }
    // SCHEMA-067. The frame's claim is the claim over the selection at the
    // variables in scope: each selected fact is a premise there.
    Application use;
    use.claim = lemma;
    const auto last = laws.emit(body.law, frame, &use, false, range, body.obligations);
    if (!last)
        throw ProofFailure("typed Law is not proven");
    // The selection stands only where the kernel accepts a proof of each claim.
    body.settle(owed);
    return body.finish(declared, std::move(steps), *last, range);
}
} // namespace

std::optional<std::size_t> Body::selected(const Sequent& declared, const source::SourceRange& range) {
    const auto claimed = laws.claims.size();
    const auto owed = obligations.size();
    const auto budget = laws.available;
    const auto written_at = location;
    // A selection that leads to no proof, or that cannot be stated, leaves
    // nothing behind: the claim keeps the reason of its first reading.
    const auto withdrawn = [&]() -> std::optional<std::size_t> {
        laws.claims.erase(laws.claims.begin() + static_cast<std::ptrdiff_t>(claimed), laws.claims.end());
        obligations.erase(obligations.begin() + static_cast<std::ptrdiff_t>(owed), obligations.end());
        laws.available = budget;
        location = written_at;
        return {};
    };
    try {
        return claim(*this, declared, range);
    } catch (const ProofFailure&) {
        return withdrawn();
    } catch (const Error&) {
        return withdrawn();
    }
}
} // namespace cppl::driver::math::proof
