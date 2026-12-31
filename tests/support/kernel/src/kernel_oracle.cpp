#include "cppl/testing/kernel_oracle.hpp"

#include "cppl/kernel/arithmetic_prefix.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/arithmetic_comparison.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/kernel_model.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::testing::kernel_oracle {

namespace k = kernel;
using kernel_generator::Mode;
using kernel_generator::Sample;
using kernel_model::Evaluator;
using kernel_model::Model;
using kernel_model::Truth;
using kernel_model::Value;

namespace {

// Exercise the producer on quantified arithmetic samples in both the
// seeded suite and the byte-driven fuzzer, even for refused proofs.
bool prefix_agrees(const Sample& sample) {
    std::vector<k::Type> locals;
    std::vector<k::Proposition> facts;
    const auto* goal = &sample.goal;
    while (const auto* all = std::get_if<k::Forall>(&goal->node)) {
        locals.push_back(all->binder);
        goal = &*all->body;
    }
    while (const auto* step = std::get_if<k::Implies>(&goal->node)) {
        facts.push_back(*step->premise);
        goal = &*step->conclusion;
    }
    k::ArithmeticPrefix prefix;
    const auto agrees = [&](const k::Proposition& target) {
        return same_arithmetic_result(prefix.system(sample.context, facts, target, locals),
                                      k::arithmetic_system(sample.context, facts, target, {}, locals));
    };
    if (!agrees(k::Proposition::falsity()) || !agrees(*goal)) {
        return false;
    }
    if (!facts.empty()) {
        const auto last = facts.back();
        facts.push_back(facts.front());
        if (!agrees(*goal)) {
            return false;
        }
        facts.back() = last;
        if (!agrees(*goal)) {
            return false;
        }
        facts.pop_back();
        facts.pop_back();
        if (!agrees(last)) {
            return false;
        }
    }
    return true;
}

// The interpretations every accepted goal is evaluated in: carriers of two and
// three elements, under different observation functions.
constexpr std::array<Model, 3> kModels{{
    Model{.seed = 1, .abstract_carrier = 2, .enumerated_width = 4, .budget = 1u << 20},
    Model{.seed = 2, .abstract_carrier = 3, .enumerated_width = 4, .budget = 1u << 20},
    Model{.seed = 3, .abstract_carrier = 1, .enumerated_width = 4, .budget = 1u << 20},
}};

template <typename Proof, typename Visit> void children(Proof& proof, Visit into) {
    std::visit(
        [&](auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, k::ForallIntroduction> ||
                          std::is_same_v<Node, k::ImplicationIntroduction>) {
                into(node.body);
            } else if constexpr (std::is_same_v<Node, k::ForallElimination> ||
                                 std::is_same_v<Node, k::ConjunctionElimination> ||
                                 std::is_same_v<Node, k::DisjunctionIntroduction> ||
                                 std::is_same_v<Node, k::FalsityElimination> ||
                                 std::is_same_v<Node, k::ExistentialIntroduction>) {
                into(node.evidence);
            } else if constexpr (std::is_same_v<Node, k::ImplicationElimination>) {
                into(node.evidence);
                into(node.premise);
            } else if constexpr (std::is_same_v<Node, k::EqualityElimination>) {
                into(node.equality);
                into(node.evidence);
            } else if constexpr (std::is_same_v<Node, k::ConditionalElimination>) {
                into(node.true_case);
                into(node.false_case);
            } else if constexpr (std::is_same_v<Node, k::LinearArithmetic>) {
                for (auto& fact : node.facts) {
                    into(fact.evidence);
                }
            } else if constexpr (std::is_same_v<Node, k::ConjunctionIntroduction>) {
                into(node.left);
                into(node.right);
            } else if constexpr (std::is_same_v<Node, k::DisjunctionElimination>) {
                into(node.evidence);
                into(node.left_case);
                into(node.right_case);
            } else if constexpr (std::is_same_v<Node, k::UnsignedInduction>) {
                into(node.base);
                into(node.step);
            } else if constexpr (std::is_same_v<Node, k::ExistentialElimination>) {
                into(node.evidence);
                into(node.consequence);
            } else {
                static_assert(std::is_same_v<Node, k::Reflexivity> || std::is_same_v<Node, k::Hypothesis> ||
                              std::is_same_v<Node, k::FloatFact> || std::is_same_v<Node, k::IntFact>);
            }
        },
        proof.node);
}

void count_rules(const k::ProofTerm& proof, std::array<bool, kRuleCount>& seen) {
    seen.at(proof.node.index()) = true;
    children(proof, [&](const auto& child) { count_rules(*child, seen); });
}

// A pass tries replacing a non-leaf with a leaf or promoting a premise,
// then recurses into individual premises. Test every change on the whole
// tree. Rechecking a detached subtree would lose its binder context.
std::optional<k::ProofTerm> shrink_once(const k::ProofTerm& proof, const Reproduces& reproduces, std::size_t& trials) {
    bool leaf = true;
    children(proof, [&](const auto&) { leaf = false; });
    if (leaf || trials == 0)
        return std::nullopt;
    std::optional<k::ProofTerm> result;
    const auto attempt = [&](const k::ProofTerm& candidate) {
        if (result || trials == 0)
            return;
        --trials;
        if (reproduces(candidate))
            result = candidate;
    };
    attempt(k::ProofTerm::reflexivity());
    attempt(k::ProofTerm::hypothesis({0}));
    children(proof, [&](const auto& child) { attempt(*child); });
    if (result || trials == 0)
        return result;
    auto parent = proof;
    children(parent, [&](k::Box<k::ProofTerm>& child) {
        if (result || trials == 0)
            return;
        const auto original = *child;
        const auto nested = shrink_once(
            original,
            [&](const auto& candidate) {
                child = k::Box<k::ProofTerm>{candidate};
                return reproduces(parent);
            },
            trials);
        if (nested) {
            child = k::Box<k::ProofTerm>{*nested};
            result = parent;
        } else {
            child = k::Box<k::ProofTerm>{original};
        }
    });
    return result;
}

bool has_damage(const k::ProofTerm& proof) {
    constexpr auto invalid = std::numeric_limits<std::uint32_t>::max();
    if (const auto* h = std::get_if<k::Hypothesis>(&proof.node))
        return h->index.value == invalid;
    if (const auto* f = std::get_if<k::FloatFact>(&proof.node))
        return f->row == invalid;
    if (const auto* i = std::get_if<k::IntFact>(&proof.node))
        return i->row == invalid;
    if (const auto* a = std::get_if<k::LinearArithmetic>(&proof.node))
        if (const auto* sum = std::get_if<k::FarkasSum>(&a->certificate.node); sum && sum->multipliers.empty())
            return true;
    bool found = false;
    children(proof, [&](const auto& child) { found = found || has_damage(*child); });
    return found;
}

std::string smaller(const k::ProofTerm& proof, const Reproduces& reproduces) {
    const auto reduced = minimize_proof(proof, reproduces);
    if (reduced == proof)
        return {};
    return "\n  smaller reproducing proof: " + k::describe(reduced);
}

// SPEC: PROOF-002, SOUND-001. Follow one path of the generated tree.
// Every premise must be checked, even under a contradictory hypothesis.
// A Box is immutable through its view, so rebuild only the selected branch.
std::size_t corrupt(k::ProofTerm& proof, kernel_generator::Choices& choices) {
    constexpr auto invalid = std::numeric_limits<std::uint32_t>::max();
    const auto rule = proof.node.index();
    std::uint32_t count = 0;
    children(proof, [&](const auto&) { ++count; });
    if (count == 0) {
        if (auto* floating = std::get_if<k::FloatFact>(&proof.node))
            floating->row = invalid;
        else if (auto* integer = std::get_if<k::IntFact>(&proof.node))
            integer->row = invalid;
        else if (auto* linear = std::get_if<k::LinearArithmetic>(&proof.node))
            linear->certificate = k::ArithmeticCertificate{k::FarkasSum{}};
        else
            proof = k::ProofTerm::hypothesis({invalid});
        return rule;
    }

    const auto selected = choices.below(count);
    std::uint32_t at = 0;
    auto changed = rule;
    children(proof, [&](k::Box<k::ProofTerm>& child) {
        if (at++ != selected)
            return;
        if (choices.one_in(2)) {
            child = k::Box<k::ProofTerm>{k::ProofTerm::hypothesis({invalid})};
        } else {
            auto nested = *child;
            changed = corrupt(nested, choices);
            child = k::Box<k::ProofTerm>{std::move(nested)};
        }
    });
    return changed;
}

std::string show(const Sample& sample) {
    return "\n  mode: " + kernel_generator::describe(sample.mode) + "\n  goal: " + k::describe(sample.goal) +
           "\n  proof: " + k::describe(sample.proof) +
           "\n  definitions: " + std::to_string(sample.context.definition_count());
}

// Every assignment of `locals` the model ranges over, as environments, up to
// `limit` of them. `exhaustive` says whether they are all of them.
std::vector<std::vector<Value>> assignments(const Evaluator& evaluator, std::span<const k::Type> locals,
                                            std::size_t limit, bool& exhaustive) {
    std::vector<std::vector<Value>> environments{{}};
    exhaustive = true;
    for (const k::Type& type : locals) {
        bool complete = false;
        const std::vector<Value> values = evaluator.domain(type, complete);
        exhaustive = exhaustive && complete;
        std::vector<std::vector<Value>> extended;
        for (const auto& environment : environments) {
            for (const Value value : values) {
                if (extended.size() >= limit) {
                    exhaustive = false;
                    break;
                }
                auto next = environment;
                next.push_back(value);
                extended.push_back(std::move(next));
            }
        }
        environments = std::move(extended);
    }
    return environments;
}

std::string show(std::span<const Value> environment) {
    std::string text = "[";
    for (std::size_t index = 0; index < environment.size(); ++index) {
        text += (index == 0 ? "" : ", ") + k::describe(environment[index]);
    }
    return text + "]";
}

} // namespace

std::string rule_name(std::size_t index) {
    static constexpr std::array<const char*, kRuleCount> names{
        "reflexivity",
        "forall-introduction",
        "forall-elimination",
        "hypothesis",
        "implication-introduction",
        "implication-elimination",
        "equality-elimination",
        "conditional-elimination",
        "linear-arithmetic",
        "conjunction-introduction",
        "conjunction-elimination",
        "disjunction-introduction",
        "disjunction-elimination",
        "falsity-elimination",
        "unsigned-induction",
        "existential-introduction",
        "existential-elimination",
        "float-fact",
        "int-fact",
    };
    static_assert(kRuleCount == 19, "a proof former was added: name it here and give the oracle a case for it");
    return index < names.size() ? names[index] : "invalid";
}

k::ProofTerm minimize_proof(k::ProofTerm proof, const Reproduces& reproduces, std::size_t trials) {
    while (auto reduced = shrink_once(proof, reproduces, trials))
        proof = std::move(*reduced);
    return proof;
}

std::optional<std::string> examine(const Sample& sample, Statistics& statistics, kernel_generator::Choices* mutations) {
    const auto mode = static_cast<std::size_t>(sample.mode);
    ++statistics.generated[mode];

    if (sample.mode == Mode::Arithmetic && !prefix_agrees(sample)) {
        return "incremental arithmetic differs from fresh translation" + show(sample);
    }

    const k::CoreLimits limits;
    const auto check_candidate = [&](const k::ProofTerm& candidate) {
        return k::check(sample.context, sample.goal, candidate, limits);
    };
    const k::CheckResult first = k::check(sample.context, sample.goal, sample.proof, limits);
    const k::CheckResult second = k::check(sample.context, sample.goal, sample.proof, limits);
    if (first.has_value() != second.has_value()) {
        return "the kernel's verdict is not deterministic" + show(sample) + smaller(sample.proof, [&](const auto& p) {
                   const auto accepted = check_candidate(p).has_value();
                   return accepted != check_candidate(p).has_value();
               });
    }
    if (!first) {
        ++statistics.rejected_roots.at(sample.proof.node.index());
        if (second.error().kind != first.error().kind || second.error().detail != first.error().detail) {
            return "the kernel's rejection is not deterministic" + show(sample) +
                   smaller(sample.proof, [&](const auto& p) {
                       const auto a = check_candidate(p);
                       const auto b = check_candidate(p);
                       return !a && !b && (a.error().kind != b.error().kind || a.error().detail != b.error().detail);
                   });
        }
        if (first.error().detail.empty()) {
            return "a rejection does not say why" + show(sample) + smaller(sample.proof, [&](const auto& p) {
                       const auto result = check_candidate(p);
                       return !result && result.error().detail.empty();
                   });
        }
        return std::nullopt;
    }

    ++statistics.accepted[mode];
    if (!(first->proposition() == sample.goal)) {
        return "the acceptance carries a proposition other than the goal" + show(sample) +
               smaller(sample.proof, [&](const auto& p) {
                   const auto result = check_candidate(p);
                   return result && result->proposition() != sample.goal;
               });
    }
    if (mutations) {
        auto damaged = sample.proof;
        const auto rule = corrupt(damaged, *mutations);
        if (k::check(sample.context, sample.goal, damaged, limits))
            return "accepted corrupted " + rule_name(rule) + show(sample) + "\n  damaged: " + k::describe(damaged) +
                   smaller(damaged, [&](const auto& p) { return has_damage(p) && check_candidate(p).has_value(); });
        ++statistics.corruptions_refused.at(rule);
    }

    std::array<bool, kRuleCount> seen{};
    count_rules(sample.proof, seen);
    bool decided = false;
    for (const Model& model : kModels) {
        Evaluator evaluator(sample.context, model);
        const Truth truth = evaluator.truth(sample.goal);
        if (truth == Truth::False) {
            return "SOUNDNESS: the kernel accepted a goal that is false in the model (seed " +
                   std::to_string(model.seed) + ", carrier " + std::to_string(model.abstract_carrier) + ")" +
                   show(sample) + smaller(sample.proof, [&](const auto& p) { return check_candidate(p).has_value(); });
        }
        decided = decided || truth == Truth::True;
    }
    if (decided) {
        ++statistics.decided[mode];
    }
    auto& outcomes = decided ? statistics.confirmed : statistics.inconclusive;
    for (std::size_t index = 0; index < kRuleCount; ++index) {
        if (seen[index]) {
            ++statistics.rules[index];
            ++outcomes[index];
        }
    }
    return std::nullopt;
}

std::optional<std::string> examine_terms(kernel_generator::Choices& choices, Statistics& statistics) {
    const kernel_generator::TermSample sample = kernel_generator::generate_term(choices);
    ++statistics.terms;
    const k::CoreLimits limits;
    const auto describe_sample = [&] {
        return "\n  term: " + k::describe(sample.term) + "\n  proposition: " + k::describe(sample.proposition) +
               "\n  argument: " + k::describe(sample.argument) + "\n  binders: " + std::to_string(sample.locals.size());
    };

    const auto typed = k::type_of(sample.context, sample.locals, sample.term, limits);
    if (!typed) {
        return "a generated term does not type-check: " + typed.error().detail + describe_sample();
    }
    const auto normal = k::normalize(sample.context, sample.term, limits);
    if (!normal) {
        // A budget or depth limit is a refusal, never a wrong answer.
        return std::nullopt;
    }
    const auto normal_type = k::type_of(sample.context, sample.locals, *normal, limits);
    if (!normal_type || !(*normal_type == *typed)) {
        return "normalization changed a term's type" + describe_sample() + "\n  normal: " + k::describe(*normal);
    }
    const auto again = k::normalize(sample.context, *normal, limits);
    if (!again || !(*again == *normal)) {
        return "normalization is not idempotent" + describe_sample() + "\n  normal: " + k::describe(*normal);
    }

    const std::span<const k::Type> outer(sample.locals.data(), sample.locals.size() - 1);
    const k::Term instantiated = k::instantiate(sample.term, sample.argument);
    const k::Proposition instantiated_proposition = k::instantiate(sample.proposition, sample.argument);
    const auto instantiated_type = k::type_of(sample.context, outer, instantiated, limits);
    if (!instantiated_type || !(*instantiated_type == *typed)) {
        return "substitution changed a term's type" + describe_sample();
    }
    // A new binder inserted `cutoff` binders in: every variable that reaches
    // past it moves out by one.
    const auto cutoff = choices.below(static_cast<std::uint32_t>(sample.locals.size() + 1));
    const std::size_t inserted_at = sample.locals.size() - cutoff;
    const k::Term shifted = k::shift(sample.term, 1, cutoff);
    const k::Proposition shifted_proposition = k::shift(sample.proposition, 1, cutoff);

    for (const Model& model : kModels) {
        Evaluator evaluator(sample.context, model);
        bool exhaustive = false;
        const auto environments = assignments(evaluator, sample.locals, 512, exhaustive);
        for (const auto& environment : environments) {
            ++statistics.term_assignments;
            const auto value = evaluator.value(sample.term, environment);
            if (!value) {
                continue;
            }
            const auto reduced = evaluator.value(*normal, environment);
            if (reduced && *reduced != *value) {
                return "normalization changed a term's value at " + show(environment) + describe_sample() +
                       "\n  normal: " + k::describe(*normal);
            }

            // Substitution: the innermost binder given the argument's value.
            const std::span<const Value> outside(environment.data(), environment.size() - 1);
            const auto argument = evaluator.value(sample.argument, outside);
            if (argument && *argument == environment.back()) {
                const auto substituted = evaluator.value(instantiated, outside);
                if (substituted && *substituted != *value) {
                    return "substitution changed a term's value at " + show(environment) + describe_sample();
                }
                const Truth before = evaluator.truth(sample.proposition, environment);
                const Truth after = evaluator.truth(instantiated_proposition, outside);
                if (before != Truth::Unknown && after != Truth::Unknown && before != after) {
                    return "substitution changed a proposition's truth at " + show(environment) + describe_sample();
                }
            }

            // Shifting: an extra binder, of any value.
            std::vector<Value> widened(environment.begin(), environment.end());
            widened.insert(widened.begin() + static_cast<std::ptrdiff_t>(inserted_at), Value{0});
            const auto moved = evaluator.value(shifted, widened);
            if (moved && *moved != *value) {
                return "shifting changed a term's value at " + show(environment) + describe_sample();
            }
            const Truth before = evaluator.truth(sample.proposition, environment);
            const Truth after = evaluator.truth(shifted_proposition, widened);
            if (before != Truth::Unknown && after != Truth::Unknown && before != after) {
                return "shifting changed a proposition's truth at " + show(environment) + describe_sample();
            }
        }
    }
    return std::nullopt;
}

} // namespace cppl::testing::kernel_oracle
