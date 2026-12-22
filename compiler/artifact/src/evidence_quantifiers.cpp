// SPEC: FORALL-001, EXISTS-001, EXISTS-003, SCHEMA-010, SCHEMA-022, SCHEMA-023, SCHEMA-025, SCHEMA-026, SCHEMA-031,
// SCHEMA-066.
// Only introduction on the right and elimination on the left may extend
// the common telescope. Every other binder stays inside its own expression.
#include "evidence_quantifiers.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "evidence_definitions.hpp"
#include "evidence_schema_reader.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

// SCHEMA-010,026. Express emptiness as a proposition in the enclosing
// scope. Retain the quantified property unless it can be lowered past
// the binder. In particular its nested domains can depend on the index.
struct FiniteProjection {
    bool unit_bounds{};
    bool used_unit{};
    std::size_t fuel{kNodes * 4};
    bool used{};

    void charge(const N& n, std::size_t depth) {
        if (depth > kDepth || !fuel)
            throw Invalid{"finite projection limit"};
        --fuel;
        for (const auto& part : n.parts)
            charge(part, depth + 1);
    }

    static bool mentions(const N& n, std::size_t slot) {
        if ((n.tag == "ref" || n.tag == "call" || n.tag == "invoke" || n.tag == "member") && n.slot == slot)
            return true;
        return std::ranges::any_of(n.parts, [&](const N& child) { return mentions(child, slot); });
    }

    static N zero(const N& bound) {
        if (bound.tag == "nat_lit")
            return N{bound.slot ? "bottom" : "top"};
        return {"eq", 0, {bound, N{"nat_lit"}}};
    }

    static N negate(N test) {
        return {"imp", 0, {std::move(test), N{"bottom"}}};
    }

    void rewrite(N& n, std::size_t scope) {
        if (n.tag == "and" || n.tag == "or" || n.tag == "imp" || n.tag == "iff") {
            for (auto& side : n.parts)
                rewrite(side, scope);
        } else if (unit_bounds && n.tag == "lt" && n.parts[1] == N{"nat_lit", 1}) {
            used_unit = true;
            const auto& bound = n.parts[0];
            n = zero(bound);
        } else if (unit_bounds && n.tag == "le" && n.parts[0] == N{"nat_lit", 1}) {
            used_unit = true;
            const auto& bound = n.parts[1];
            n = negate(zero(bound));
        } else if (n.tag == "lt" && n.parts[0] == N{"nat_lit"}) {
            n = negate(zero(n.parts[1]));
        } else if (n.tag == "le" && n.parts[1] == N{"nat_lit"}) {
            n = zero(n.parts[0]);
        } else if (n.tag == "all" || n.tag == "some") {
            auto& property = n.parts[1];
            rewrite(property, scope + 1);
            const auto& domain = n.parts[0];
            if (domain.tag != "fin")
                return;
            used = true;
            const bool universal = n.tag == "all";
            auto guard = zero(domain.parts[0]);
            auto body = mentions(property, scope) ? std::move(n) : remove_unused_binder(property, scope);
            if (universal)
                n = N{"or", 0, {std::move(guard), std::move(body)}};
            else
                n = N{"and", 0, {negate(std::move(guard)), std::move(body)}};
        }
    }
};

// The original body has already been checked under its binder. This
// equivalence applies in both polarities without creating a witness.
void reduce_empty(N& formula) {
    if (formula.tag == "all" || formula.tag == "some") {
        const auto& domain = formula.parts[0];
        if (domain.tag == "fin" && domain.parts.front() == N{"nat_lit"}) {
            formula = N{formula.tag == "all" ? "top" : "bottom"};
            return;
        }
        reduce_empty(formula.parts[1]);
    } else if (formula.tag == "and" || formula.tag == "or" || formula.tag == "imp" || formula.tag == "iff") {
        for (auto& child : formula.parts)
            reduce_empty(child);
    }
}

// FORALL-001, EXISTS-003. Both bodies are under the same fresh
// binder, after weakening and type checking. For every actual witness
// the universal supplies this conjunct. Nothing here supplies a witness
// or a fact about a different predicate, argument or domain.
bool discharge_conjunct(N& property, const N& fact) {
    if (property == fact) {
        property = N{"top"};
        return true;
    }
    if (property.tag != "and")
        return false;
    const bool left = discharge_conjunct(property.parts[0], fact);
    return discharge_conjunct(property.parts[1], fact) || left;
}

void specialize_universal(N& premise, N& goal) {
    if (premise.tag == "and") {
        for (auto& side : premise.parts)
            specialize_universal(side, goal);
    } else if (premise.tag == "all" && premise.parts[0] == goal.parts[0] &&
               discharge_conjunct(goal.parts[1], premise.parts[1])) {
        // Only the scalar subgoal is strengthened. The original
        // typed certificate retains the full universal hypothesis.
        premise = N{"top"};
    }
}

// A dependent call must never be treated as an arbitrary outer scalar.
// Select a term in the enclosing telescope, then require *both* equality
// to that term and the full property specialized at the same term.
struct Selection {
    const Telescope& context;
    const N& domain;
    N local{"ref", context.size()};
    bool finite{domain.tag == "fin"};
    N index{finite ? N{"value", 0, {local}} : local};

    bool dependent(const N& n, bool applied = false) const {
        if (applied && n == local)
            return true;
        const bool inside = applied || n.tag == "call" || n.tag == "invoke";
        return std::ranges::any_of(n.parts, [&](const N& child) { return dependent(child, inside); });
    }

    const N* equality(const N& p) const {
        if (p.tag == "and") {
            if (const auto* first = equality(p.parts[0]))
                return first;
            return equality(p.parts[1]);
        }
        if (p.tag != "eq")
            return nullptr;
        for (std::size_t i = 0; i < 2; ++i) {
            const auto& rhs = p.parts[1 - i];
            if (p.parts[i] != index || dependent(rhs, true) || (finite && rhs.tag != "value"))
                continue;
            const auto& actual = finite ? rhs.parts[0] : rhs;
            if (infer_type(actual, context) == domain)
                return &actual;
        }
        return nullptr;
    }

    const N* argument(const N& p, const N& fact) const {
        if (p.tag == "and") {
            if (const auto* first = argument(p.parts[0], fact))
                return first;
            return argument(p.parts[1], fact);
        }
        if (fact.tag == "and") {
            if (const auto* first = argument(p, fact.parts[0]))
                return first;
            return argument(p, fact.parts[1]);
        }
        if ((p.tag != "call" && p.tag != "invoke") || p.tag != fact.tag || p.slot != fact.slot ||
            p.parts.size() != fact.parts.size())
            return nullptr;
        for (std::size_t i = 0; i < p.parts.size(); ++i) {
            const auto& actual = fact.parts[i];
            if (p.parts[i] == local && infer_type(actual, context) == domain &&
                rebase(p, context.size(), context.size(), &actual) == fact)
                return &actual;
        }
        return nullptr;
    }

    void specialize(N& p, const Telescope& premises) const {
        if (!dependent(p))
            return;
        const auto* actual = equality(p);
        for (const auto& fact : premises) {
            if (actual)
                break;
            actual = argument(p, fact);
        }
        if (!actual)
            return;
        auto body = rebase(p, context.size(), context.size(), actual);
        N guard{"eq", 0, {index, finite ? N{"value", 0, {*actual}} : *actual}};
        p = N{"and", 0, {std::move(guard), std::move(body)}};
    }
};

// A producer-supplied term cannot refer to a path-local proof. Check the
// syntax before using the same full inference as a source application.
bool total_argument(const N& n) {
    if (n.tag == "ref" || n == N{"nat_lit"})
        return n.parts.empty();
    if (n.tag == "fst" || n.tag == "snd" || n.tag == "value" || n.tag == "size")
        return !n.slot && n.parts.size() == 1 && n.parts.front().tag == "ref" && n.parts.front().parts.empty();
    if (n.tag == "reapply") {
        if (n.parts.size() < 2 || n.slot != n.parts.size() - 1)
            return false;
        const auto& head = n.parts.front().tag;
        return (head == "call" || head == "invoke" || head == "reapply") &&
               std::ranges::all_of(n.parts.begin(), n.parts.end(), total_argument);
    }
    if (n.tag == "member" || n.tag == "invoke") {
        if (n.parts.empty() || n.parts.front().tag != "field_at" || !n.parts.front().parts.empty())
            return false;
        if (n.tag == "member")
            return n.parts.size() == 1;
        return n.parts.size() > 1 && std::ranges::all_of(n.parts.begin() + 1, n.parts.end(), total_argument);
    }
    return n.tag == "call" && !n.parts.empty() && std::ranges::all_of(n.parts, total_argument);
}

// SCHEMA-022,026. Only after validating the complete witness tree.
// The internal head carries no ordinal and is inferred before its inputs.
void open_applications(N& n) {
    for (auto& child : n.parts)
        open_applications(child);
    if (n.tag == "reapply") {
        n.tag = "result_call";
        n.slot = 0;
    }
}

// FORALL-001, SCHEMA-026,067. Number only consequences of conjunction
// elimination. A conditional or a disjunction cannot supply a universal.
struct SelectionReplay {
    const Telescope& context;
    std::vector<const N*> universals;
    std::size_t remaining{kNodes * 4};

    void collect(const N& premise) {
        if (premise.tag == "all")
            universals.push_back(&premise);
        else if (premise.tag == "and")
            for (const auto& child : premise.parts)
                collect(child);
    }

    void charge(const N& term, std::size_t depth = 0) {
        if (!remaining || depth > kDepth)
            throw Invalid{"selected instance limit"};
        --remaining;
        for (const auto& child : term.parts)
            charge(child, depth + 1);
    }

    N actual(N term, const N& domain) const {
        if (!total_argument(term))
            throw Invalid{"expected a total instance argument"};
        open_applications(term);
        if (infer_type(term, context) != domain)
            throw Invalid{"selected instance domain mismatch"};
        return term;
    }

    N specialize(const N& record) {
        if (record.tag != "instance" || record.slot >= universals.size())
            throw Invalid{"invalid universal premise reference"};
        N fact = *universals[record.slot];
        for (const auto& input : record.parts) {
            if (fact.tag != "all")
                throw Invalid{"extra universal argument"};
            const auto term = actual(input, fact.parts[0]);
            fact = rebase(fact.parts[1], context.size(), context.size(), &term);
            charge(fact);
        }
        if (fact.tag == "all")
            throw Invalid{"missing universal argument"};
        return fact;
    }

    // SCHEMA-029. Split only the requested equality. The original
    // endpoints and each intermediate value are shared by adjacent links.
    void chain(N& goal, const N& via) {
        if (via.slot || via.parts.empty() || via.parts.size() > kDepth || (goal.tag != "eq" && goal.tag != "heq"))
            throw Invalid{"invalid intermediate equality"};
        const auto domain = infer_type(goal.parts[0], context);
        auto last = std::move(goal.parts[1]);
        const auto equation = [&](N a, N b) {
            return N{goal.tag, 0, {std::move(a), std::move(b)}};
        };
        auto next = actual(via.parts.front(), domain);
        auto links = equation(std::move(goal.parts[0]), next);
        for (std::size_t i = 1; i < via.parts.size(); ++i) {
            auto value = actual(via.parts[i], domain);
            links = N{"and", 0, {std::move(links), equation(std::move(next), value)}};
            next = std::move(value);
        }
        goal = N{"and", 0, {std::move(links), equation(std::move(next), std::move(last))}};
        charge(goal);
    }

    void check(Telescope& premises, N& goal, const N& plan) {
        // Keep all references stable until the last instance has been read.
        Telescope selected;
        for (const auto& p : premises)
            collect(p);
        if (universals.empty())
            throw Invalid{"no universal premise in scope"};
        for (const auto& record : plan.parts) {
            if (record.tag == "via" && &record == &plan.parts.back())
                chain(goal, record);
            else
                selected.push_back(specialize(record));
        }
        universals.clear();
        for (auto& fact : selected)
            premises.push_back(std::move(fact));
    }
};

struct Instances {
    const std::vector<N>& context;
    std::size_t fuel{kNodes * 4};
    std::vector<std::pair<N, N>> terms{};
    bool used_component{};
    bool used_supply{};
    std::optional<std::pair<N, N>> supplied{};

    void supply(N term) {
        if ((term.tag != "call" && term.tag != "invoke" && term.tag != "reapply" && term.tag != "member") ||
            !total_argument(term))
            throw Invalid{"invalid supplied application"};
        open_applications(term);
        auto type = infer_type(term, context);
        if (!ordinary(type) || terms.size() >= kSlots)
            throw Invalid{"invalid supplied result"};
        if (std::ranges::any_of(terms, [&](const auto& entry) { return entry.second == term; }))
            throw Invalid{"duplicate supplied application"};
        supplied.emplace(std::move(type), std::move(term));
    }

    // SCHEMA-009. Only the common telescope supplies pairs. Inference
    // opens the second component at this pair's actual first projection.
    void components() {
        for (std::size_t i = 0; i < context.size(); ++i) {
            if (context[i].tag != "sigma")
                continue;
            for (const auto* tag : {"fst", "snd"}) {
                if (terms.size() == kSlots)
                    throw Invalid{"quantified term limit"};
                N projection{tag, 0, {N{"ref", i}}};
                auto type = infer_type(projection, context);
                terms.emplace_back(std::move(type), std::move(projection));
            }
        }
    }

    // Collect only terms defined in the common context. An occurrence
    // below a quantifier may use an outer variable but never its local.
    bool collect(const N& n) {
        if (n.tag == "lambda" || n.tag == "match" || n.tag == "choice" || n.tag == "at" || n.tag == "transport" ||
            n.tag == "ctor")
            return false;
        if (n.tag == "all" || n.tag == "some") {
            collect(n.parts[1]);
            return false;
        }
        if (n.tag == "ref")
            return n.slot < context.size();
        const bool call = n.tag == "call" || n.tag == "invoke" || n.tag == "member";
        bool closed = !call || n.slot < context.size();
        for (const auto& child : n.parts)
            if (!collect(child))
                closed = false;
        if ((call || n.tag == "result_call") && closed &&
            std::ranges::none_of(terms, [&](const auto& entry) { return entry.second == n; })) {
            auto type = infer_type(n, context);
            if (type.tag != "fn" && type.tag != "prop") {
                if (terms.size() >= kSlots)
                    throw Invalid{"quantified term limit"};
                terms.emplace_back(std::move(type), n);
            }
        }
        return closed;
    }

    // Keep the universal itself alongside consequences of elimination.
    // Keep an existential alongside sufficient introduction obligations.
    // Nothing here asserts that the context enumerates a whole domain.
    N expand(const N& n, bool positive) {
        if (!fuel)
            throw Invalid{"quantified reduction limit"};
        --fuel;
        if (n.tag == "imp" || n.tag == "and" || n.tag == "or") {
            auto left = expand(n.parts.front(), n.tag == "imp" ? !positive : positive);
            return {n.tag, 0, {std::move(left), expand(n.parts.back(), positive)}};
        }
        if (n.tag != (positive ? "some" : "all"))
            return n;
        std::vector<N> choices{n};
        const auto add = [&](const N& actual) {
            const auto body = rebase(n.parts[1], context.size(), context.size(), &actual);
            choices.push_back(expand(body, positive));
        };
        for (std::size_t i = 0; i < context.size(); ++i)
            if (context[i] == n.parts[0])
                add({"ref", i});
        for (const auto& [type, term] : terms)
            if (type == n.parts[0]) {
                if (term.tag == "fst" || term.tag == "snd")
                    used_component = true;
                add(term);
            }
        if (supplied && supplied->first == n.parts[0]) {
            used_supply = true;
            add(supplied->second);
        }
        if (n.parts[0].tag == "natural" || n.parts[0].tag == "integer")
            add({n.parts[0].tag == "natural" ? "nat_lit" : "int_lit"});
        while (choices.size() > 1) {
            std::vector<N> next;
            for (std::size_t i = 0; i < choices.size(); i += 2) {
                if (i + 1 == choices.size()) {
                    next.push_back(std::move(choices[i]));
                    continue;
                }
                N pair{positive ? "or" : "and"};
                pair.parts.push_back(std::move(choices[i]));
                pair.parts.push_back(std::move(choices[i + 1]));
                next.push_back(std::move(pair));
            }
            choices = std::move(next);
        }
        return std::move(choices.front());
    }
};

void introduce(N& n, std::vector<N>& context) {
    if (context.size() >= kSlots)
        throw Invalid{"quantified context limit"};
    context.push_back(std::move(n.parts[0]));
    auto body = std::move(n.parts[1]);
    n = std::move(body);
}

void weaken(N& n, std::size_t before, std::size_t after) {
    if (before != after)
        n = rebase(n, before, after);
}

// EXISTS-005, SCHEMA-026. On entry the whole premise lives in context.
// On return it lives under all fresh witnesses from this subtree.
bool open_conjuncts(N& premise, std::vector<N>& context, std::size_t depth) {
    if (depth > kDepth)
        throw Invalid{"conjunctive witness depth limit"};
    if (premise.tag == "some") {
        introduce(premise, context);
        open_conjuncts(premise, context, depth + 1);
        return true;
    }
    if (premise.tag != "and")
        return false;
    const auto before = context.size();
    auto& left = premise.parts[0];
    auto& right = premise.parts[1];
    const bool opened_left = open_conjuncts(left, context, depth + 1);
    const auto middle = context.size();
    weaken(right, before, middle);
    const bool opened_right = open_conjuncts(right, context, depth + 1);
    weaken(left, middle, context.size());
    return opened_left || opened_right;
}
} // namespace

QuantifierPlan unwrap_projection(SchemaNode& edge, bool structural) {
    const auto take_edge = [&] {
        auto inner = std::move(edge.parts.at(0));
        if (inner.tag != "direct" && inner.tag != "forall_elim")
            throw Invalid{"invalid quantifier projection edge"};
        return inner;
    };
    if (edge.tag == "focus" || edge.tag == "combined") {
        const bool focus = edge.tag == "focus";
        if (focus) {
            if (!structural || edge.slot || edge.parts.empty())
                throw Invalid{"malformed instance selection"};
        } else if (!structural || edge.slot > 1 || edge.parts.empty() || edge.parts.size() > 9)
            throw Invalid{"malformed combined projection"};
        auto inner = take_edge();
        edge.parts.erase(edge.parts.begin());
        QuantifierPlan plan{focus ? Projection::Focus : Projection::Combined, std::move(edge)};
        edge = std::move(inner);
        return plan;
    }
    if (edge.tag == "supply") {
        if (!structural || edge.slot || edge.parts.size() != 2)
            throw Invalid{"malformed supplied application"};
        auto inner = take_edge();
        auto term = std::move(edge.parts.back());
        edge = std::move(inner);
        return {Projection::Supply, std::move(term)};
    }
    Projection mode = Projection::None;
    if (edge.tag == "finite")
        mode = Projection::Finite;
    else if (edge.tag == "finite_unit")
        mode = Projection::Unit;
    else if (edge.tag == "components")
        mode = Projection::Components;
    else if (edge.tag == "unpack")
        mode = Projection::Unpack;
    else if (edge.tag == "branches")
        mode = Projection::Branches;
    else
        return {Projection::None};
    if (!structural || edge.slot || edge.parts.size() != 1)
        throw Invalid{"malformed quantifier projection"};
    edge = take_edge();
    return {mode};
}

namespace {
void project_finite(std::size_t scope, std::vector<SchemaNode>& premises, SchemaNode& goal, Projection mode) {
    const bool unit_bounds = mode == Projection::Unit;
    FiniteProjection projection{.unit_bounds = unit_bounds || mode == Projection::Combined};
    const auto apply = [&](N& formula) {
        projection.charge(formula, 0);
        projection.rewrite(formula, scope);
        projection.charge(formula, 0);
    };
    for (auto& premise : premises)
        apply(premise);
    apply(goal);
    if (unit_bounds && !projection.used_unit)
        throw Invalid{"unused unit bound"};
    if (!projection.used)
        throw Invalid{"unused finite projection"};
}

struct Composition {
    const N& records;
    std::size_t leaves{}, consumed{};
    bool opened{}, projected{};

    const N* next() {
        const auto leaf = leaves++;
        if (consumed == records.parts.size())
            return nullptr;
        const auto& record = records.parts[consumed];
        if (record.tag != "witness" || record.parts.size() != 1 || record.slot < leaf)
            throw Invalid{"invalid branch witness"};
        if (record.slot != leaf)
            return nullptr;
        ++consumed;
        return &record.parts.front();
    }

    void finish() const {
        if (consumed != records.parts.size())
            throw Invalid{"unmatched branch witness"};
        if (records.slot + (leaves > 1) + opened + projected + (consumed != 0) < 2)
            throw Invalid{"unused projection composition"};
    }
};

void quantify(std::vector<SchemaNode>& context, std::vector<SchemaNode>& premises, SchemaNode& goal, bool numeric,
              const QuantifierPlan& plan, Composition* composition = nullptr) {
    const bool components = composition || plan.mode == Projection::Components;
    const bool unpack = composition || plan.mode == Projection::Unpack;
    reduce_empty(goal);
    for (auto& premise : premises)
        reduce_empty(premise);
    std::vector<std::size_t> scopes(premises.size(), context.size());
    while (goal.tag == "all" || goal.tag == "imp") {
        if (goal.tag == "all") {
            introduce(goal, context);
        } else {
            scopes.push_back(context.size());
            premises.push_back(std::move(goal.parts[0]));
            auto body = std::move(goal.parts[1]);
            goal = std::move(body);
        }
    }
    const auto goal_scope = context.size();
    bool opened = false;
    for (std::size_t i = 0; i < premises.size(); ++i) {
        auto& p = premises[i];
        if (p.tag == "some" || (unpack && p.tag == "and")) {
            weaken(p, scopes[i], context.size());
            while (p.tag == "some")
                introduce(p, context);
            if (unpack && p.tag == "and" && open_conjuncts(p, context, 0))
                opened = true;
            scopes[i] = context.size();
        }
    }
    if (!composition) {
        if (unpack && !opened)
            throw Invalid{"unused conjunctive witness"};
    }
    // A witness is fresh even when the goal already binds a variable of
    // the same type. Relocate all inner binders before comparing atoms.
    weaken(goal, goal_scope, context.size());
    for (std::size_t i = 0; i < premises.size(); ++i)
        weaken(premises[i], scopes[i], context.size());
    if (plan.mode == Projection::Focus)
        return SelectionReplay{context, {}}.check(premises, goal, plan.supplied);
    if (numeric && goal.tag == "some" && (goal.parts[0].tag == "fin" || goal.parts[0].tag == "natural")) {
        for (auto& premise : premises)
            specialize_universal(premise, goal);
        Selection{context, goal.parts[0]}.specialize(goal.parts[1], premises);
    }
    const auto quantified = [](const auto& self, const N& n) -> bool {
        if (n.tag == "all" || n.tag == "some")
            return true;
        return std::ranges::any_of(n.parts, [&](const auto& child) { return self(self, child); });
    };
    Instances instances{context};
    const auto* local = composition ? composition->next() : nullptr;
    if (quantified(quantified, goal) ||
        std::ranges::any_of(premises, [&](const N& p) { return quantified(quantified, p); })) {
        instances.collect(goal);
        for (const auto& premise : premises)
            instances.collect(premise);
        if (components)
            instances.components();
        if (plan.mode == Projection::Supply)
            instances.supply(plan.supplied);
        if (local)
            instances.supply(*local);
    }
    // Keep the witness binder intact for reconstruction of the integer
    // existential, including when outer binders were just introduced.
    if (!(numeric && goal.tag == "some"))
        goal = instances.expand(goal, true);
    for (auto& premise : premises)
        premise = instances.expand(premise, false);
    if (composition) {
        if (local && !instances.used_supply)
            throw Invalid{"unused branch witness"};
        composition->opened |= opened;
        composition->projected |= instances.used_component;
        return;
    }
    if (components && !instances.used_component)
        throw Invalid{"unused pair projection"};
    if (plan.mode == Projection::Supply && !instances.used_supply)
        throw Invalid{"unused supplied application"};
}

// Only descend along the positive prefix. Duplicating the entire prefix
// keeps each binder at its original depth, even over an empty domain.
N* split_point(N& goal) {
    auto* p = &goal;
    while (p->tag == "all" || p->tag == "imp") {
        if (p->tag == "imp" && p->parts[0].tag == "or")
            return p;
        p = &p->parts[1];
    }
    return p->tag == "and" || p->tag == "iff" ? p : nullptr;
}

void separate(N& left, N& right) {
    if (left.tag == "iff") {
        left.tag = right.tag = "imp";
        std::swap(right.parts[0], right.parts[1]);
    } else if (left.tag == "and") {
        auto a = std::move(left.parts[0]);
        auto b = std::move(right.parts[1]);
        left = std::move(a);
        right = std::move(b);
    } else {
        auto a = std::move(left.parts[0].parts[0]);
        auto b = std::move(right.parts[0].parts[1]);
        left.parts[0] = std::move(a);
        right.parts[0] = std::move(b);
    }
}

// A leaf owns its terms and its newly opened variables. No reference in
// a sibling's plan participates in the reconstruction of this leaf.
struct Selections {
    const Telescope& leaves;
    std::size_t next{};

    QuantifierPlan take() {
        if (next >= leaves.size() || leaves[next].tag != "leaf" || leaves[next].slot != next)
            throw Invalid{"invalid selected branch"};
        return {Projection::Focus, leaves[next++]};
    }
};

// A universal that the split would bring onto the positive prefix of a
// branch, where `quantify` introduces it.
bool opens_universal(const N& n) {
    if (n.tag == "all")
        return true;
    if (n.tag == "imp")
        return n.parts.size() == 2 && opens_universal(n.parts[1]);
    return (n.tag == "and" || n.tag == "iff") && std::ranges::any_of(n.parts, opens_universal);
}

ObligationBody branches(Sequent input, std::size_t original, std::size_t& splits, Composition* composition,
                        SequentMode mode = {}, Selections* selections = nullptr) {
    auto* left = split_point(input.body);
    // SCHEMA-094. In the congruent scalar reading a conjunction is split
    // only to reach a universal: the observation reading decides the rest.
    if (left && mode.congruent && left->tag == "and" && !opens_universal(*left))
        left = nullptr;
    if (left) {
        if (splits == 7)
            throw Invalid{"quantified branch limit"};
        ++splits;
        auto other = input;
        separate(*left, *split_point(other.body));
        auto a = branches(std::move(input), original, splits, composition, mode, selections);
        auto b = branches(std::move(other), original, splits, composition, mode, selections);
        // Uniform structural proof permits a different interpretation of
        // the same tokens in each conjunct. No relation table is shared.
        return {kernel::Proposition::conjunction(std::move(a.formula), std::move(b.formula)),
                std::max(a.atoms, b.atoms)};
    }
    if (!composition) {
        if (!splits)
            throw Invalid{"unused quantified branches"};
    }
    auto plan = selections ? selections->take() : QuantifierPlan{Projection::None};
    quantify(input.context, input.hypotheses, input.body, mode.numeric, plan, composition);
    return checked_leaf(std::move(input), original, mode);
}

// A specialization owes the conjunction of all instantiated prerequisites.
// Each universal conjunct needs its own arbitrary inputs before lowering
// observations, even when two conjuncts use the same domain.
bool universal_conjunct(const N& n) {
    return n.tag == "all" || (n.tag == "and" && std::ranges::any_of(n.parts, universal_conjunct));
}
} // namespace

ObligationBody reconstruct(Sequent input, std::size_t original, SequentMode mode, const QuantifierPlan& plan) {
    auto& [context, guards, hypotheses, body] = input;
    if (mode.numeric && !mode.split && body.tag == "and" && universal_conjunct(body)) {
        std::size_t splits = 0;
        return branches(std::move(input), original, splits, nullptr, mode);
    }
    if (!mode.numeric) {
        collection_observations(body, context);
        for (auto& h : hypotheses)
            collection_observations(h, context);
    }
    const bool selected =
        plan.mode == Projection::Focus && !plan.supplied.parts.empty() && plan.supplied.parts.front().tag == "leaf";
    if (selected || plan.mode == Projection::Branches || plan.mode == Projection::Combined) {
        if (mode.product)
            throw Invalid{"invalid product branches"};
        std::size_t splits = 0;
        if (selected) {
            Selections selections{plan.supplied.parts};
            auto result = branches(std::move(input), original, splits, nullptr, {}, &selections);
            if (selections.next != selections.leaves.size())
                throw Invalid{"unused selected branch"};
            return result;
        }
        if (plan.mode == Projection::Branches)
            return branches(std::move(input), original, splits, nullptr);
        Composition composition{plan.supplied};
        if (plan.supplied.slot)
            project_finite(context.size(), hypotheses, body, plan.mode);
        auto result = branches(std::move(input), original, splits, &composition);
        composition.finish();
        return result;
    }
    if (plan.mode == Projection::Finite || plan.mode == Projection::Unit)
        project_finite(context.size(), hypotheses, body, plan.mode);
    if (!mode.product)
        quantify(context, hypotheses, body, mode.numeric, plan);
    else if (plan.mode != Projection::None && plan.mode != Projection::Finite && plan.mode != Projection::Unit)
        throw Invalid{"invalid product projection"};
    if (mode.split)
        constructor_cases(context, hypotheses, body);
    return checked_leaf(std::move(input), original, mode);
}
} // namespace cppl::artifact::detail
