// SPEC: FORALL-001, SCHEMA-009, SCHEMA-026, SCHEMA-029, SCHEMA-067.
// Search only. The reader reopens the original universals, checks the
// arguments and rebuilds every link, without trusting a match or a path.
#include "cppl/artifact/evidence.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using Nodes = std::vector<N>;

bool equation(const N& n) {
    return (n.tag == "eq" || n.tag == "heq") && n.parts.size() == 2;
}

struct Rule {
    const N& body;
    std::size_t base, arity, ordinal;
    std::vector<const N*> types{};

    bool variable(const N& term) const {
        return term.tag == "ref" && term.slot >= base && term.slot - base < arity;
    }

    bool linear(const N& term, bool& used) const {
        if (variable(term))
            return !std::exchange(used, true);
        return std::ranges::all_of(term.parts, [&](const N& child) { return linear(child, used); });
    }
};

// A proposal is a sequence of typed arguments, never a statement that
// the producer expects the checker to believe.
struct Match {
    const Rule& rule;
    N record{"instance", rule.ordinal, Nodes(rule.arity)};

    bool complete() const {
        return std::ranges::none_of(record.parts, [](const auto& a) { return a.tag.empty(); });
    }

    bool bind(const N& pattern, const N& term) {
        if (rule.variable(pattern)) {
            auto& argument = record.parts[pattern.slot - rule.base];
            if (argument.tag.empty())
                argument = term;
            return argument == term;
        }
        if (pattern.tag != term.tag || pattern.slot != term.slot || pattern.parts.size() != term.parts.size())
            return false;
        for (std::size_t i = 0; i < pattern.parts.size(); ++i)
            if (!bind(pattern.parts[i], term.parts[i]))
                return false;
        return true;
    }
};

struct Search {
    std::size_t fuel{16384};
    std::size_t storage{artifact::kMaxEvidenceText};
    std::size_t universals{};
    std::vector<Rule> rules;
    struct Fact {
        N atom;
        N instance;
        std::vector<std::size_t> premises;
    };
    std::vector<Fact> known;

    bool step() {
        if (!fuel)
            return false;
        --fuel;
        return true;
    }

    void collect(const N& p, std::size_t base) {
        if (p.tag == "named" || p.tag == "and") {
            for (const auto& child : p.parts)
                collect(child, base);
            return;
        }
        const auto* body = &p;
        std::size_t arity = 0;
        std::vector<const N*> types;
        while (body->tag == "all" && body->parts.size() == 2) {
            ++arity;
            types.push_back(&body->parts[0]);
            body = &body->parts[1];
        }
        if (!arity) {
            known.push_back({p, {}, {}});
            if (equation(p))
                rules.push_back({p, base, 0, 0});
            return;
        }
        // A single instance supplies every conjunct. Keep its original
        // ordinal so that replay can specialize the entire body once.
        const auto ordinal = universals++;
        std::vector<const N*> parts;
        conjuncts(*body, parts);
        for (const auto* part : parts)
            rules.push_back({*part, base, arity, ordinal, types});
    }

    // A binder that the matched conjunct does not read takes a parameter
    // of its type, since the instance specializes the whole premise. Only
    // a type closed in the Law's context qualifies; the reader checks the
    // type of every argument again.
    const Nodes* context{};
    bool fill(Match& match) const {
        const auto& rule = match.rule;
        for (std::size_t k = 0; k < rule.arity; ++k) {
            if (!match.record.parts[k].tag.empty())
                continue;
            const auto& type = *rule.types[k];
            const auto found = std::ranges::find(*context, type);
            if (opens(type, rule.base) || found == context->end())
                return false;
            match.record.parts[k] = N{"ref", static_cast<std::size_t>(found - context->begin())};
        }
        return true;
    }
    static bool opens(const N& n, std::size_t base) {
        return (n.tag == "ref" && n.slot >= base) ||
               std::ranges::any_of(n.parts, [&](const N& child) { return opens(child, base); });
    }

    // Substituted slots belong to the caller. Copy those subtrees
    // without matching any of their slots a second time.
    std::optional<N> copy(const N& n, const Match* match, std::size_t depth) {
        if (depth > 32 || !step())
            return {};
        if (match && match->rule.variable(n))
            return copy(match->record.parts[n.slot - match->rule.base], nullptr, depth);
        N result{n.tag, n.slot};
        for (const auto& child : n.parts) {
            auto part = copy(child, match, depth + 1);
            if (!part)
                return {};
            result.parts.push_back(std::move(*part));
        }
        return result;
    }

    struct State {
        N term;
        std::size_t parent;
        N instance;
        bool right;
    };
    std::vector<State> paths;
    std::map<std::string, std::size_t> seen;
    std::set<std::pair<std::size_t, std::size_t>> pending;

    static std::size_t difference(const N& a, const N& b) {
        if (a.tag != b.tag || a.slot != b.slot || a.parts.size() != b.parts.size())
            return 1 + a.parts.size() + b.parts.size();
        std::size_t score = 0;
        for (std::size_t i = 0; i < a.parts.size(); ++i)
            score += difference(a.parts[i], b.parts[i]);
        return score;
    }

    // Search from both endpoints. All changes below an operation will
    // require congruence at that exact operation during reconstruction.
    bool visit(N& term, N& root, std::size_t parent, std::size_t depth, bool congruence) {
        if (depth > 32)
            return false;
        for (const auto& rule : rules) {
            if (!equation(rule.body))
                continue;
            for (std::size_t i = 0; i < 2; ++i) {
                if (!step())
                    return false;
                const auto& pattern = rule.body.parts[i];
                // In the expanding direction a bare variable can duplicate
                // the entire tree. Keep linear expansions at the endpoints.
                // The contracting direction still matches anywhere.
                bool used = false;
                if (rule.variable(pattern) && (depth || !rule.linear(rule.body.parts[1 - i], used)))
                    continue;
                Match match{rule};
                if (!match.bind(pattern, term) || !match.complete())
                    continue;
                auto result = copy(rule.body.parts[1 - i], &match, depth);
                if (!result)
                    continue;
                std::swap(term, *result);
                const auto key = artifact::encode_schema(root);
                if (!key.empty()) {
                    if (key.size() > storage) {
                        fuel = 0;
                        std::swap(term, *result);
                        return false;
                    }
                    const bool right = paths[parent].right;
                    const auto [it, fresh] = seen.emplace(key, paths.size());
                    const bool joined = !fresh && paths[it->second].right != right;
                    if (fresh || joined) {
                        storage -= key.size();
                        paths.push_back({root, parent, rule.arity ? std::move(match.record) : N{}, right});
                        if (joined)
                            return true;
                        pending.emplace(difference(root, paths[right ? 0 : 1].term), paths.size() - 1);
                    }
                }
                std::swap(term, *result);
            }
        }
        if (congruence && (term.tag == "call" || term.tag == "invoke"))
            for (auto& child : term.parts)
                if (child.tag != "field_at" && visit(child, root, parent, depth + 1, true))
                    return true;
        return false;
    }

    static void select(N& plan, const N& record) {
        if (!record.parts.empty() && std::ranges::find(plan.parts, record) == plan.parts.end())
            plan.parts.push_back(record);
    }

    bool connect(const N& goal, N& plan, bool congruence) {
        paths.clear();
        seen.clear();
        pending.clear();
        for (const auto& endpoint : goal.parts) {
            const auto key = artifact::encode_schema(endpoint);
            if (key.empty() || !seen.emplace(key, paths.size()).second)
                return false;
            pending.emplace(0, paths.size());
            paths.push_back({endpoint, paths.size(), {}, !paths.empty()});
        }
        // Prefer terms sharing the opposite endpoint's structure. Break
        // ties in insertion order for deterministic certificates.
        while (!pending.empty() && fuel) {
            const auto i = pending.begin()->second;
            pending.erase(pending.begin());
            auto current = paths[i].term;
            if (!visit(current, current, i, 0, congruence))
                continue;
            auto left = paths.size() - 1;
            auto right = seen.at(artifact::encode_schema(paths[left].term));
            if (paths[left].right)
                std::swap(left, right);
            N via{"via"};
            // Include the meeting point only once. The two endpoints
            // always come from the requested goal.
            while (left > 1) {
                select(plan, paths[left].instance);
                if (right > 1 || paths[left].term != goal.parts[1])
                    via.parts.push_back(paths[left].term);
                left = paths[left].parent;
            }
            std::ranges::reverse(via.parts);
            while (right > 1) {
                select(plan, paths[right].instance);
                right = paths[right].parent;
                if (right > 1)
                    via.parts.push_back(paths[right].term);
            }
            if (congruence && !via.parts.empty())
                plan.parts.push_back(std::move(via));
            return true;
        }
        return false;
    }

    // Join the antecedents of a quantified implication against known
    // atoms. The proposed instance retains its full premise. A new
    // consequence may guide a later match, but supplies no evidence.
    static void conjuncts(const N& p, std::vector<const N*>& out) {
        if (p.tag == "and") {
            for (const auto& child : p.parts)
                conjuncts(child, out);
        } else
            out.push_back(&p);
    }

    bool derive(const Match& match, const std::vector<const N*>& inputs, std::vector<std::size_t>& used,
                const N& result, const N& goal) {
        if (known.size() >= 64)
            return false;
        if (used.size() < inputs.size()) {
            const auto count = known.size();
            for (std::size_t i = 0; i < count; ++i) {
                if (!step())
                    break;
                auto trial = match;
                if (trial.bind(*inputs[used.size()], known[i].atom)) {
                    used.push_back(i);
                    if (derive(trial, inputs, used, result, goal))
                        return true;
                    used.pop_back();
                }
            }
        } else if (match.complete()) {
            auto atom = copy(result, &match, 0);
            if (atom && std::ranges::find(known, *atom, &Fact::atom) == known.end()) {
                known.push_back({std::move(*atom), match.record, used});
                return known.back().atom == goal;
            }
        }
        return false;
    }

    // Every dependency is earlier. Trace the successful derivation
    // backwards once, then emit only its instances in premise order.
    void dependencies(N& plan, std::size_t target) const {
        std::vector<bool> needed(target + 1);
        needed[target] = true;
        for (auto i = target + 1; i > 0; --i)
            if (needed[i - 1])
                for (auto prerequisite : known[i - 1].premises)
                    needed[prerequisite] = true;
        for (std::size_t i = 0; i <= target; ++i)
            if (needed[i])
                select(plan, known[i].instance);
    }

    void consequences(const N& goal, N& plan) {
        for (std::size_t i = 0; i < known.size(); ++i)
            if (known[i].atom == goal)
                return dependencies(plan, i);
        const auto previous = plan.parts.size();
        std::size_t before = 0;
        do {
            before = known.size();
            for (const auto& rule : rules) {
                if (!step() || plan.parts.size() >= 64)
                    return;
                if (!rule.arity)
                    continue;
                auto* conclusion = &rule.body;
                std::vector<const N*> inputs;
                while (conclusion->tag == "imp" && conclusion->parts.size() == 2) {
                    conjuncts(conclusion->parts[0], inputs);
                    conclusion = &conclusion->parts[1];
                }
                Match match{rule};
                if (match.bind(*conclusion, goal) && (match.complete() || (inputs.empty() && fill(match))))
                    select(plan, match.record);
                std::vector<std::size_t> used;
                if (!inputs.empty() && inputs.size() <= 32 && derive(Match{rule}, inputs, used, *conclusion, goal)) {
                    plan.parts.resize(previous);
                    dependencies(plan, known.size() - 1);
                    return;
                }
            }
        } while (known.size() != before && fuel);
    }

    // Transport a known predicate along whole-argument equalities. Only
    // propose instances. Relations::predicate will require the original
    // predicate, receiver and all the equalities at those arguments.
    bool transport(const N& goal, N& plan) {
        if (goal.tag != "call" && goal.tag != "invoke" && goal.tag != "holds" && goal.tag != "contains")
            return false;
        for (const auto& fact : known) {
            const auto& from = fact.atom;
            if (!fact.instance.tag.empty() || from.tag != goal.tag || from.slot != goal.slot ||
                from.parts.size() != goal.parts.size() || (goal.tag == "invoke" && from.parts[0] != goal.parts[0]))
                continue;
            const auto previous = plan.parts.size();
            bool found = true;
            for (std::size_t i = 0; i < goal.parts.size(); ++i) {
                if (from.parts[i] != goal.parts[i] &&
                    !connect(N{"eq", 0, {from.parts[i], goal.parts[i]}}, plan, false)) {
                    found = false;
                    break;
                }
            }
            if (found)
                return true;
            plan.parts.resize(previous);
        }
        return false;
    }

    void solve(const N& goal, N& plan, bool whole = true) {
        if (goal.tag == "and") {
            for (const auto& child : goal.parts)
                solve(child, plan, false);
        } else if (!(equation(goal) && connect(goal, plan, whole))) {
            const auto before = plan.parts.size();
            consequences(goal, plan);
            if (plan.parts.size() == before)
                transport(goal, plan);
        }
    }

    bool propose(const N& statement, const N& required, N& plan) {
        auto scope = statement.parts[0].parts.size();
        context = &statement.parts[0].parts;
        for (const auto& premise : statement.parts[1].parts)
            collect(premise, scope);
        const auto* goal = &required;
        while ((goal->tag == "imp" || goal->tag == "all") && goal->parts.size() == 2) {
            if (goal->tag == "imp")
                collect(goal->parts.front(), scope);
            else
                ++scope;
            goal = &goal->parts.back();
        }
        if (!universals)
            return false;
        solve(*goal, plan);
        return true;
    }
};
} // namespace

artifact::SchemaNode select_instances(const N& statement, const N& edge, const N& required, bool split) {
    N plan{"focus", 0, {edge}};
    Search search;
    if (!split)
        return search.propose(statement, required, plan) ? plan : N{};
    std::vector<const N*> goals;
    Search::conjuncts(required, goals);
    if (goals.size() < 2 || goals.size() > 8)
        return {};
    for (const auto* goal : goals) {
        N leaf{"leaf", plan.parts.size() - 1};
        Search local;
        local.fuel = search.fuel;
        local.storage = search.storage;
        if (!local.propose(statement, *goal, leaf))
            return {};
        plan.parts.push_back(std::move(leaf));
        search.fuel = local.fuel;
        search.storage = local.storage;
    }
    return plan;
}

// Specialize a premise at the arbitrary variables of the goal itself.
// Both telescopes start in the statement's context, so their dependent
// domains must agree in order. SelectionReplay checks each substitution.
artifact::SchemaNode select_binders(const N& statement, const N& edge, const N& required) {
    const auto base = statement.parts[0].parts.size();
    Search search;
    for (const auto& premise : statement.parts[1].parts)
        search.collect(premise, base);
    N plan{"focus", 0, {edge}};
    std::size_t next = 0;
    for (const auto& rule : search.rules) {
        // All conjuncts share a single instance of the entire premise.
        if (!rule.arity || rule.ordinal < next)
            continue;
        next = rule.ordinal + 1;
        const auto* goal = &required;
        N instance{"instance", rule.ordinal};
        for (const auto* domain : rule.types) {
            if (goal->tag != "all" || goal->parts.size() != 2 || goal->parts[0] != *domain)
                break;
            instance.parts.push_back(N{"ref", base + instance.parts.size()});
            goal = &goal->parts[1];
        }
        if (instance.parts.size() == rule.arity)
            plan.parts.push_back(std::move(instance));
    }
    return plan.parts.size() > 1 ? plan : N{};
}
} // namespace cppl::driver::math
