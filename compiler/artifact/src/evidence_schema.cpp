// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-025 to SCHEMA-031,
// SCHEMA-066 through SCHEMA-068, SCHEMA-070 to SCHEMA-073, COLLTERM-004.
// This reduction consumes typed slots, never source names, solver results
// or a producer's account of which arguments happened to be equal.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"
#include "evidence_collection_terms.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"
#include "evidence_schema_types.hpp"
#include "evidence_terminal.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using P = kernel::Proposition;
using detail::charge_domain;
using detail::check_proposition;
using detail::check_type;
using detail::field_type;
using detail::infer_type;
using detail::Invalid;
using detail::kDepth;
using detail::kNodes;
using detail::kSlots;
using detail::lookup;
using detail::open_domain;
using detail::ordinary;
using detail::require;
using detail::same_structure;
using detail::shape;
using detail::slot;
using detail::value_level;
using detail::Witnesses;

// Uniform matching accumulates substitutions only from checked occurrences
// in the corresponding parameter types. No desired result participates.
struct Substitution {
    const std::vector<N>& formal;
    const std::vector<N>& actual;
    std::map<std::size_t, N> sorts;
    std::map<std::size_t, N> values;
    std::map<std::size_t, N> levels;
    std::size_t fuel{kNodes * 4};
    std::map<std::size_t, N> lengths{};

    N universe(const N& sort) const {
        if (sort.parts.empty())
            return sort;
        const auto i = sort.parts.front().slot;
        require(levels.contains(i), "unresolved universe level");
        auto level = levels.at(i);
        require(level.slot <= 255 - sort.slot, "universe level overflow");
        level.slot += sort.slot;
        return level;
    }

    void bind_sort(std::size_t index, const N& to) {
        N level{"sort"};
        if (to.tag == "sort") {
            check_type(to, actual, true);
            require(to.slot < 255, "universe successor overflow");
            level = to;
            ++level.slot;
        } else {
            require(ordinary(to), "expected a type argument");
            check_type(to, actual, false);
            level = value_level(to, actual);
        }
        require(universe(lookup(formal, index)) == level && sorts.emplace(index, to).first->second == to,
                "incompatible parametric Law application");
    }

    // Infer only at type positions closed in the caller. Check indices after substitution.
    void infer_component(const N& from, const N& to) {
        if (from.tag == "fn" && to.tag == "fn")
            infer_components(from, to);
        if (from.tag == to.tag && !to.parts.empty() &&
            (shape(from, "seq", 1) || shape(from, "sized", 2) || shape(from, "map", 2)))
            infer_component(from.parts.front(), to.parts.front());
        if (from.tag == "rigid") {
            bind_sort(from.slot, open_domain(to, {}, actual.size()));
            return;
        }
        if (from.tag == "fiber" && to.tag == "fiber" && values.contains(from.slot) &&
            values.at(from.slot) == N{"ref", to.slot} && from.parts.size() == to.parts.size())
            for (std::size_t i = 0; i < from.parts.size(); ++i)
                infer_component(from.parts[i], to.parts[i]);
    }

    void infer_components(const N& from, const N& signature) {
        require(signature.parts.size() == from.parts.size(), "dependent signature arity mismatch");
        for (std::size_t i = 0; i < from.parts.size(); ++i)
            infer_component(from.parts[i], signature.parts[i]);
    }

    void match(const N& from, const N& to) {
        if (from.tag == "sigma" && to.tag == "sigma")
            infer_components(from, to);
        if (from.tag == "sized" || from.tag == "fiber")
            infer_component(from, to);
        if (from.tag == "sized" || from.tag == "fin" || from.tag == "subtype" || from.tag == "sigma" ||
            from.tag == "fiber") {
            require(apply(from) == to, "dependent argument index or domain mismatch");
            return;
        }
        if (from.tag == "rigid") {
            require(to.tag != "sort" && to.tag != "level", "expected a value argument");
            bind_sort(from.slot, to);
            return;
        }
        require(from.tag == to.tag && from.slot == to.slot && from.parts.size() == to.parts.size(),
                "incompatible parametric Law application");
        for (std::size_t i = 0; i < from.parts.size(); ++i)
            match(from.parts[i], to.parts[i]);
    }

    // Replace slots [keep, source) simultaneously. Slots before keep
    // are the captured lexical environment. Those after source are
    // bound inside the expression and move by target - source.
    struct Frame {
        std::size_t keep, source, target;
        const std::map<std::size_t, N>* terms;
    };

    N rewrite(const N& n, Frame frame, std::size_t bound, std::size_t depth) {
        require(fuel != 0 && depth <= 2 * kDepth && frame.target + bound <= kSlots, "typed substitution budget");
        --fuel;
        // COLLTERM-004. In a Law instance a size only observes the
        // lengths of the checked argument. Move those lengths under
        // local binders just as the complete argument would move.
        if (frame.terms == &values && shape(n, "size", 1) && slot(n.parts[0], "ref", frame.source)) {
            if (const auto it = lengths.find(n.parts[0].slot); it != lengths.end())
                return rewrite(it->second, {frame.target, frame.target, frame.target + bound, nullptr}, 0, depth + 1);
        }
        if (frame.terms == &values && n.tag == "ref" && levels.contains(n.slot)) {
            const auto& level = levels.at(n.slot);
            return level.parts.empty() ? N{"numeral", level.slot} : N{"ref", level.parts[0].slot};
        }
        if (frame.terms == &values && n.tag == "sort")
            return universe(n);
        if (n.tag == "rigid" && frame.terms == &values) {
            require(sorts.contains(n.slot), "unresolved type parameter");
            return sorts.at(n.slot);
        }
        N out{n.tag, n.slot};
        for (std::size_t i = 0; i < n.parts.size(); ++i) {
            auto inner = bound;
            if (i == 1 && (n.tag == "all" || n.tag == "some" || n.tag == "step"))
                ++inner;
            if (i == 1 && n.tag == "lambda")
                inner += n.parts.front().parts.size();
            if (n.tag == "params")
                inner += i;
            out.parts.push_back(rewrite(n.parts[i], frame, inner, depth + 1));
        }
        if (n.tag == "fiber" && frame.terms == &values) {
            require(values.contains(n.slot), "unresolved type family");
            const auto& family = values.at(n.slot);
            if (family.tag == "ref") {
                out.slot = family.slot;
                return out;
            }
            require(shape(family, "family_body", 2), "missing family body");
            if (family.parts[0].tag == "telescope") {
                require(family.parts[0].parts.size() == out.parts.size(), "family arity mismatch");
                auto result = detail::specialized(family.parts[1], out.parts);
                charge_domain(result, fuel, depth);
                return result;
            }
            require(out.parts.size() == 1, "missing family index");
            return open_domain(family.parts.back(), out.parts, actual.size(), fuel, depth);
        }
        if (n.tag == "result_call") {
            require(out.parts.size() > 1);
            N head = std::move(out.parts.front());
            out.parts.erase(out.parts.begin());
            out.tag = "call";
            return invoke(std::move(head), std::move(out), frame.target + bound, depth);
        }
        const bool projection = n.tag == "member" || n.tag == "invoke";
        if ((!projection && n.tag != "ref" && n.tag != "call") || n.slot < frame.keep)
            return out;
        if (n.slot >= frame.source) {
            require(n.slot - frame.source < bound, "escaped binder");
            out.slot = frame.target + (n.slot - frame.source);
            return out;
        }
        require(frame.terms && frame.terms->contains(n.slot), "unresolved value parameter");
        const auto here = frame.target + bound;
        auto v = rewrite(frame.terms->at(n.slot), {frame.target, frame.target, here, nullptr}, 0, depth + 1);
        if (n.tag == "ref")
            return v;
        if (projection && v.tag == "record") {
            const auto field = out.parts.front().slot;
            require(field < v.parts.size() - 1, "missing dictionary field");
            N selected = std::move(v.parts[1 + field]);
            if (n.tag == "member")
                return selected;
            v = std::move(selected);
            out.tag = "call";
            out.parts.erase(out.parts.begin());
        }
        return invoke(std::move(v), std::move(out), here, depth);
    }

    N invoke(N v, N out, std::size_t here, std::size_t depth) {
        if (out.tag == "call" && (v.tag == "call" || v.tag == "invoke" || v.tag == "result_call")) {
            out.tag = "result_call";
            out.slot = 0;
            out.parts.insert(out.parts.begin(), std::move(v));
            return out;
        }
        if (v.tag == "ref") {
            out.slot = v.slot;
            return out;
        }
        if (v.tag == "member" && out.tag == "call") {
            out.tag = "invoke";
            out.slot = v.slot;
            out.parts.insert(out.parts.begin(), v.parts.front());
            return out;
        }
        require(shape(v, "lambda", 2) && v.parts.front().parts.size() == out.parts.size() &&
                    here + out.parts.size() <= kSlots,
                "lambda application arity mismatch");
        std::map<std::size_t, N> arguments;
        for (std::size_t i = 0; i < out.parts.size(); ++i)
            arguments.emplace(here + i, std::move(out.parts[i]));
        return rewrite(v.parts.back(), {here, here + out.parts.size(), here, &arguments}, 0, depth + 1);
    }

    N apply(const N& n) {
        return rewrite(n, {0, formal.size(), actual.size(), &values}, 0, 0);
    }

    void family(const N& from, const N& arg) const {
        auto index = from.parts.front();
        if (index.tag == "telescope") {
            if (slot(arg, "ref", actual.size())) {
                require(actual[arg.slot] == from, "different family telescope");
                return;
            }
            require(shape(arg, "family_body", 2), "missing family literal");
            auto body = arg.parts[1];
            if (arg.parts[0].tag != "telescope" && index.parts.size() == 1 && arg.parts[0] == index.parts[0]) {
                body = open_domain(body, {N{arg.parts[0].tag == "sort" ? "rigid" : "ref", 0}}, 0);
            } else
                require(arg.parts[0] == index, "family argument telescope mismatch");
            check_type(body, index.parts, false);
            require(ordinary(body) && value_level(body, index.parts) == from.parts.back(),
                    "family result universe mismatch");
            return;
        }
        if (index.tag == "sort")
            index = universe(index);
        if (slot(arg, "ref", actual.size())) {
            require(actual[arg.slot] == N{"family", 0, {index}}, "different family index type");
            return;
        }
        require(shape(arg, "family_body", 2) && arg.parts[0] == index && actual.size() < kSlots,
                "family argument domain mismatch");
        auto inner = actual;
        inner.push_back(index);
        auto body = open_domain(arg.parts[1], {N{index.tag == "sort" ? "rigid" : "ref", actual.size()}}, 0);
        check_type(body, inner, false);
        require(ordinary(body), "expected a family of value types");
    }

    void dependent(const N& from, const N& arg) {
        if (slot(arg, "ref", actual.size())) {
            require(actual[arg.slot].tag == "pi", "dependent function signature mismatch");
            infer_components(from, actual[arg.slot]);
            const auto expected = apply(from);
            require(expected == actual[arg.slot], "dependent function signature mismatch");
            return;
        }
        require(shape(arg, "lambda", 2), "expected dependent lambda");
        const auto signature = infer_type(arg, actual);
        infer_components(from, signature);
        const auto expected = apply(from);
        std::vector<N> locals;
        for (const auto& part : signature.parts) {
            const auto domain = open_domain(expected.parts[locals.size()], locals, actual.size());
            require(part == domain, "dependent lambda type mismatch");
            locals.push_back({"ref", actual.size() + locals.size()});
        }
    }
};

Substitution arguments(const std::vector<N>& formals, const std::vector<N>& actuals, const N& edge,
                       std::size_t argument) {
    Substitution substitution{formals, actuals, {}, {}, {}};
    const bool explicit_types = edge.parts.size() == formals.size() + argument;
    require(argument || explicit_types, "definition arity mismatch");
    for (std::size_t i = 0; i < formals.size(); ++i) {
        if (formals[i].tag == "sort" && !explicit_types)
            continue;
        require(argument < edge.parts.size(), "incompatible parametric Law application");
        const auto& arg = edge.parts[argument++];
        const auto position = arg.slot;
        if (formals[i].tag == "level") {
            if (slot(arg, "numeral", 256))
                substitution.levels.emplace(i, N{"sort", position});
            else {
                require(slot(arg, "ref", actuals.size()) && actuals[position].tag == "level",
                        "expected a level argument");
                substitution.levels.emplace(i, N{"sort", 0, {N{"base", position}}});
            }
            continue;
        }
        if (formals[i].tag == "sort") {
            if (slot(arg, "ref", actuals.size()))
                substitution.bind_sort(i, N{"rigid", position});
            else
                substitution.bind_sort(i, arg);
            continue;
        }
        if (formals[i].tag == "family")
            substitution.family(formals[i], arg);
        else if (formals[i].tag == "pi")
            substitution.dependent(formals[i], arg);
        else if (formals[i].tag == "dict") {
            const auto& dict = formals[i].parts;
            if (slot(arg, "ref", actuals.size())) {
                const auto& other = actuals[position];
                require(other.tag == "dict" && same_structure(formals[i], other), "different structure declaration");
                if (dict[1].tag == "parameters") {
                    const auto& inputs = dict[1].parts[1];
                    const auto& outputs = other.parts[1].parts[1];
                    substitution.infer_components(inputs, outputs);
                    require(substitution.apply(inputs) == outputs, "different ordered structure arguments");
                } else
                    substitution.match(dict[1], other.parts[1]);
            } else {
                require(arg.tag == "record" && arg.slot == 0 && arg.parts.size() + 1 == dict.size() &&
                            arg.parts[0] == dict[0],
                        "incompatible dictionary argument");
                for (std::size_t j = 2; j < dict.size(); ++j)
                    substitution.match(field_type(dict[j].parts[1], dict[1]), infer_type(arg.parts[j - 1], actuals));
            }
        } else if (formals[i].tag == "fn" && edge.tag == "use") {
            try {
                substitution.match(formals[i], infer_type(arg, actuals));
            } catch (const Invalid&) {
                throw Invalid{"incompatible function argument"};
            }
        } else
            substitution.match(formals[i], infer_type(arg, actuals));
        substitution.values.emplace(i, arg);
    }
    require(argument == edge.parts.size() &&
                substitution.sorts.size() + substitution.levels.size() + substitution.values.size() == formals.size(),
            "incompatible parametric Law application");
    return substitution;
}

N instantiate(const N& law, const N& edge, const std::vector<SchemaClaim>& prefix, N* concluded = nullptr) {
    require(edge.tag == "forall_elim" && edge.slot < prefix.size() && !edge.parts.empty(),
            "missing or cyclic typed Law dependency");
    const auto& earlier = prefix[edge.slot];
    require(shape(earlier.statement, "law", 4) && earlier.identity.size() == 64);
    require(shape(edge.parts[0], "d" + earlier.identity, 0), "typed Law dependency identity mismatch");
    const auto& prior = earlier.statement.parts;
    const auto& formals = prior[0].parts;
    const auto& actuals = law.parts[0].parts;
    auto substitution = arguments(formals, actuals, edge, 1);
    for (const auto& [index, value] : substitution.values)
        if (detail::is_sequence_term(value))
            substitution.lengths.emplace(index, detail::sequence_total(value));
    detail::TypedDefinitions conversions;
    const auto apply = [&](const N& term) {
        auto value = substitution.apply(term);
        conversions.expand(value, actuals);
        return value;
    };
    N result{"top"};
    auto context = actuals;
    // SCHEMA-028,067. Rebuild the declaration's reflection environment
    // in order, at the actual carrier and operation. Every fact used for
    // typing remains a separate proof obligation at this application.
    for (const auto& premise : prior[1].parts) {
        auto fact = apply(premise);
        check_proposition(fact, context);
        conversions.reflection(fact, context);
        result = N{"and", 0, {std::move(result), std::move(fact)}};
    }
    if (concluded) {
        // SCHEMA-077. A writer that binds this conclusion without stating it
        // asks for it here. The statement that carries it is checked below.
        *concluded = apply(prior[2]);
        return result;
    }
    require(apply(prior[2]) == law.parts[2], "instantiated result differs from the requested goal");
    return result;
}

// SCHEMA-070. A written proof is a list of steps around the edge that closes
// its last goal. Nothing of the body except these records reaches the reader.
std::vector<N> take_steps(N& edge) {
    if (edge.tag != "cut")
        return {};
    require(!edge.slot && edge.parts.size() >= 2 && edge.parts.size() <= 2 * kSlots, "malformed proof steps");
    std::vector<N> steps;
    for (std::size_t i = 1; i < edge.parts.size(); ++i)
        steps.push_back(std::move(edge.parts[i]));
    auto inner = std::move(edge.parts.front());
    edge = std::move(inner);
    return steps;
}

// SCHEMA-071, SCHEMA-072. One step moves the sequent. An introduction opens
// the goal's leading binder or antecedent. A lemma adds the conclusion of an
// earlier claim that was stated over exactly this context and these premises.
// The claim that results is still the declared one.
void advance(const N& step, const std::vector<SchemaClaim>& prefix, N& law, std::vector<N>& context,
             Witnesses& witnesses, detail::TypedDefinitions& definitions) {
    auto& ctx = law.parts[0].parts;
    auto& given = law.parts[1].parts;
    auto& goal = law.parts[2];
    if (shape(step, "intro", 0)) {
        if (shape(goal, "all", 2)) {
            const auto scope = context.size();
            require(scope < kSlots, "quantified context limit");
            // The binder takes the next slot. Binders inside the premises move past it.
            for (auto& premise : given)
                premise = detail::rebase(premise, scope, scope + 1);
            for (auto& entry : witnesses.known)
                entry.second = detail::rebase(entry.second, scope, scope + 1);
            ctx.push_back(goal.parts[0]);
            context.push_back(std::move(goal.parts[0]));
        } else {
            require(shape(goal, "imp", 2) && given.size() < kDepth, "no binder or premise to introduce");
            definitions.reflection(goal.parts[0], context);
            given.push_back(std::move(goal.parts[0]));
        }
        auto rest = std::move(goal.parts[1]);
        goal = std::move(rest);
        return;
    }
    require(step.tag == "lemma" && step.slot < prefix.size() && step.parts.size() == 1 && given.size() < kDepth,
            "malformed proof step");
    const auto& earlier = prefix[step.slot];
    require(shape(earlier.statement, "law", 4) && earlier.identity.size() == 64);
    require(shape(step.parts[0], "d" + earlier.identity, 0), "typed Law dependency identity mismatch");
    const auto& prior = earlier.statement.parts;
    require(prior[0].parts == ctx && prior[1].parts == given, "lemma proven under a different context or premises");
    definitions.reflection(prior[2], context);
    given.push_back(prior[2]);
}

void domain(std::vector<N>& guards, const N& t, const N& v) {
    if (t.tag == "fin")
        guards.push_back({"lt", 0, {N{"value", 0, {v}}, t.parts.front()}});
    if (t.tag == "sized")
        guards.push_back({"eq", 0, {N{"size", 0, {v}}, t.parts.back()}});
    if (t.tag == "subtype")
        guards.push_back(open_domain(t.parts.back(), {N{"value", 0, {v}}}, v.slot));
    if (t.tag == "sigma") {
        N first{"fst", 0, {v}};
        domain(guards, t.parts.front(), first);
        domain(guards, open_domain(t.parts.back(), {first}, v.slot), N{"snd", 0, {v}});
    }
}

// Interpret the structural proof uniformly at every valuation. An atom
// is an opaque equality token. No decision or equality rule may inspect it.
struct Reduction {
    std::map<std::string, std::uint32_t> atoms;
    detail::Relations relations;
    std::vector<N> context;
    std::deque<N> companions;
    std::vector<std::string> stated;
    std::size_t fuel{kNodes * 4};
    bool decisions{};
    static kernel::Type token() {
        return kernel::Type::value("cppl:typed-law-atom");
    }
    static P truth() {
        return P::implication(P::falsity(), P::falsity());
    }

    P atom(const N& n) {
        const auto key = encode_schema(n);
        require(!key.empty());
        const auto [it, inserted] = atoms.emplace(key, static_cast<std::uint32_t>(atoms.size() + 1));
        require(!inserted || atoms.size() <= kSlots, "typed atom limit");
        return P::equality(token(), kernel::Term::variable({it->second}), kernel::Term::variable({0}));
    }

    // SCHEMA-029, SCHEMA-010. A finite index is its natural value, so two
    // indices of one substituted type are equal exactly when their values
    // are. The identity of the indices and the equation of their values
    // denote one atom. A subtype value is observed only through `value`.
    bool restricted(const N& a, const N& b) const {
        const auto type = infer_type(a, context);
        return type.tag == "fin" && type == infer_type(b, context);
    }

    bool carriers(const N& a, const N& b) const {
        return a.tag == "value" && b.tag == "value" && restricted(a.parts.front(), b.parts.front());
    }

    // An equation of index values also links the indices themselves.
    // The companion reduces to the premise's own atom.
    void relate(const N& premise) {
        if (premise.tag == "and") {
            for (const auto& child : premise.parts)
                relate(child);
            return;
        }
        if (premise.tag != "eq" && premise.tag != "heq")
            return;
        const auto* a = &premise.parts[0];
        const auto* b = &premise.parts[1];
        while (carriers(*a, *b)) {
            companions.push_back({premise.tag, 0, {a->parts.front(), b->parts.front()}});
            relations.collect(companions.back());
            a = &companions.back().parts[0];
            b = &companions.back().parts[1];
        }
    }

    // Equality symmetry is constructive. No ordering of the source
    // values is involved in this choice of a canonical direction.
    static N directed(const N& a, const N& b) {
        return encode_schema(a) < encode_schema(b) ? N{"eq", 0, {a, b}} : N{"eq", 0, {b, a}};
    }

    // SCHEMA-029. The equations that an assumption in force can give: itself,
    // a conjunct, a case or the conclusion of an implication, each as its
    // exact reading in `equality` leaves it. Model: `given_equations`.
    void state(const N& assumption) {
        if (assumption.tag == "imp")
            return state(assumption.parts[1]);
        if (assumption.tag == "and" || assumption.tag == "or" || assumption.tag == "iff") {
            state(assumption.parts[0]);
            return state(assumption.parts[1]);
        }
        if (assumption.tag != "eq" && assumption.tag != "heq")
            return;
        const auto* a = &assumption.parts[0];
        const auto* b = &assumption.parts[1];
        for (bool open = true; open;) {
            if (carriers(*a, *b)) {
                a = &a->parts.front();
                b = &b->parts.front();
            } else if (a->tag == "ctor" && b->tag == "ctor" && a->slot == b->slot && a->parts.size() == 2 &&
                       b->parts.size() == 2) {
                a = &a->parts.back();
                b = &b->parts.back();
            } else if (a->tag == "down")
                a = &a->parts[0].parts[0];
            else if (b->tag == "down")
                b = &b->parts[0].parts[0];
            else
                open = false;
        }
        stated.push_back(encode_schema(directed(*a, *b)));
    }

    // The condition implies the equation, which does not imply it. Where an
    // assumption in force can give the equation itself, either one is enough.
    // Model: `required_sound`, `assumption_required`.
    P sufficient(const N& a, const N& b, P condition) {
        auto equation = directed(a, b);
        if (std::ranges::find(stated, encode_schema(equation)) == stated.end())
            return condition;
        return P::disjunction(atom(equation), std::move(condition));
    }

    P equality(const N& a, const N& b, bool positive) {
        if (a == b)
            return truth();
        if (carriers(a, b))
            return equality(a.parts.front(), b.parts.front(), positive);
        if (positive) {
            if (auto path = relations.path(a, b))
                return formula(*path, false);
            if (restricted(a, b))
                if (auto path = relations.path(N{"value", 0, {a}}, N{"value", 0, {b}}))
                    return formula(*path, false);
            if (auto facts = relations.extensional(a, b, context))
                return formula(*facts, false);
            // Both arms have already been checked with their own
            // lexical witnesses. Each equality stays under its guard.
            if (decisions && a.tag == "choice") {
                const auto decision = relations.reflection(a.parts[0]);
                auto guard = formula(decision ? decision->parts[1] : a.parts[0], false);
                auto yes = P::implication(guard, equality(a.parts[1], b, true));
                auto no = P::implication(P::implication(std::move(guard), P::falsity()), equality(a.parts[2], b, true));
                auto arms = P::conjunction(std::move(yes), std::move(no));
                if (decision)
                    arms = P::conjunction(formula(*decision, false), std::move(arms));
                return sufficient(a, b, std::move(arms));
            }
            if (decisions && b.tag == "choice")
                return equality(b, a, true);
        }
        if (a.tag == "ctor" && b.tag == "ctor") {
            if (a.slot != b.slot)
                return P::falsity();
            if (a.parts.size() == 2 && b.parts.size() == 2)
                return equality(a.parts.back(), b.parts.back(), positive);
        }
        if (a.tag == "down")
            return equality(a.parts[0].parts[0], b, positive);
        if (b.tag == "down")
            return equality(a, b.parts[0].parts[0], positive);
        if (positive && a.tag == "size") {
            const auto t = infer_type(a.parts.front(), context);
            if (t.tag == "sized" && t.parts.back() == b)
                return truth();
        }
        if (positive && b.tag == "size") {
            const auto t = infer_type(b.parts.front(), context);
            if (t.tag == "sized" && t.parts.back() == a)
                return truth();
        }
        // Sufficient in positive position only. Congruence has no converse.
        if (positive && (a.tag == "size" || a.tag == "at") && a.tag == b.tag &&
            infer_type(a.parts[0], context) == infer_type(b.parts[0], context)) {
            auto carrier = equality(a.parts[0], b.parts[0], true);
            if (a.tag == "at")
                carrier = P::conjunction(std::move(carrier), equality(a.parts[1], b.parts[1], true));
            return sufficient(a, b, std::move(carrier));
        }
        if (positive && a.tag == b.tag && a.slot == b.slot &&
            (a.tag == "call" || (a.tag == "invoke" && a.parts.front() == b.parts.front()) ||
             (a.tag == "result_call" &&
              infer_type(a.parts.front(), context) == infer_type(b.parts.front(), context)))) {
            const std::size_t first = a.tag == "invoke" ? 1 : 0;
            require(a.parts.size() > first && a.parts.size() == b.parts.size());
            auto out = equality(a.parts[first], b.parts[first], true);
            for (std::size_t i = first + 1; i < a.parts.size(); ++i)
                if (a.parts[i] != b.parts[i])
                    out = P::conjunction(std::move(out), equality(a.parts[i], b.parts[i], true));
            return sufficient(a, b, std::move(out));
        }
        return atom(directed(a, b));
    }

    // An antecedent is in force for its conclusion alone.
    P concluded(const N& antecedent, const N& conclusion, bool positive) {
        const auto scope = stated.size();
        if (positive)
            state(antecedent);
        auto out = formula(conclusion, positive);
        stated.resize(scope);
        return out;
    }

    P formula(const N& n, bool positive) {
        require(fuel != 0, "typed formula reduction limit");
        --fuel;
        if (n.tag == "top")
            return truth();
        if (n.tag == "bottom")
            return P::falsity();
        if (n.tag == "holds" && n.parts[0].tag == "decide")
            return formula(n.parts[0].parts[0], positive);
        if (positive && n.tag == "contains")
            if (auto facts = relations.membership(n))
                return formula(*facts, false);
        if (decisions && positive && n.tag == "or")
            if (auto reflection = relations.decision(n))
                return formula(*reflection, false);
        if (positive && (n.tag == "call" || n.tag == "invoke" || n.tag == "result_call" || n.tag == "holds"))
            if (auto facts = relations.predicate(n))
                return formula(*facts, false);
        if (n.tag == "eq" || n.tag == "heq")
            return equality(n.parts[0], n.parts[1], positive);
        if (positive && detail::finite_bound(n, context))
            return truth();
        if (n.tag == "lt" && shape(n.parts[1], "nat_lit", 0))
            return P::falsity();
        if (n.tag == "iff") {
            auto a = formula(n.parts[0], false);
            auto b = formula(n.parts[1], false);
            auto ab = P::implication(std::move(a), concluded(n.parts[0], n.parts[1], positive));
            auto ba = P::implication(std::move(b), concluded(n.parts[1], n.parts[0], positive));
            return P::conjunction(std::move(ab), std::move(ba));
        }
        if (n.tag == "imp") {
            auto left = formula(n.parts[0], false);
            return P::implication(std::move(left), concluded(n.parts[0], n.parts[1], positive));
        }
        if (n.tag == "and" || n.tag == "or") {
            auto left = formula(n.parts[0], positive);
            auto right = formula(n.parts[1], positive);
            return n.tag == "and" ? P::conjunction(std::move(left), std::move(right))
                                  : P::disjunction(std::move(left), std::move(right));
        }
        return atom(n);
    }
};

} // namespace

SchemaNode detail::apply_definition(const SchemaNode& d, const SchemaNode& call, const Telescope& context) {
    auto substitution = arguments(d.parts[1].parts, context, call, 0);
    const auto expected = substitution.apply(d.parts[2]);
    check_type(expected, context, expected.tag == "sigma");
    auto result = substitution.apply(d.parts[3]);
    require(infer_type(result, context) == expected, "instantiated definition type mismatch");
    return result;
}

SchemaNode detail::rebase(const SchemaNode& expression, std::size_t prefix, std::size_t target,
                          const SchemaNode* argument) {
    const std::vector<N> empty;
    Substitution substitution{empty, empty, {}, {}, {}};
    std::map<std::size_t, N> binding;
    if (argument)
        binding.emplace(prefix, *argument);
    return substitution.rewrite(expression, {prefix, prefix + binding.size(), target, &binding}, 0, 0);
}

SchemaNode detail::remove_unused_binder(const SchemaNode& body, std::size_t slot) {
    const std::vector<N> empty;
    Substitution substitution{empty, empty, {}, {}, {}};
    return substitution.rewrite(body, {slot, slot + 1, slot, nullptr}, 0, 0);
}

namespace {
std::expected<SchemaClaim, std::string> reduce(std::string_view certificate, const std::vector<SchemaClaim>& prefix,
                                               SchemaNode* required, SchemaNode* concluded, SchemaReading* read) {
    try {
        auto law = detail::read_schema(certificate);
        detail::complete_group(prefix, &law);
        source::Hasher identity;
        identity.update_field(kernel::kKernelVersion);
        identity.update_field(kernel::kFormalCoreVersion);
        identity.update_field(certificate);
        if (law.tag == "scalar") {
            auto goal = detail::scalar_goal(law, prefix);
            return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
        }
        const bool numeric = law.tag == "numeric";
        // SCHEMA-094. The second bit of a scalar reading's slot asks for
        // congruent reads and calls.
        const bool congruent = numeric && law.slot >= 2;
        if (congruent)
            law.slot -= 2;
        const bool mixed = numeric && law.slot == 1;
        const bool decisions = law.tag == "law" && law.slot == 1;
        if (mixed || decisions)
            law.slot = 0;
        if (numeric)
            law.tag = "law";
        require(shape(law, "law", 4) || shape(law, "law", 5));
        detail::check_nominals(law);
        detail::TypedDefinitions definitions;
        if (law.parts.size() == 5) {
            Witnesses{}.resolve(law.parts.back());
            for (const auto& decl : law.parts.back().parts)
                require(!decl.parts.empty() && detail::identifier(decl.parts[0]), "invalid definition name");
            definitions.read(law.parts.back());
            law.parts.pop_back();
        }
        definitions.open(law, prefix, read ? read->computed : std::set<std::size_t>{});
        auto& ctx = law.parts[0];
        auto& given = law.parts[1];
        require(ctx.tag == "context" && !ctx.slot && given.tag == "given" && !given.slot &&
                given.parts.size() <= kDepth);
        std::vector<N> context;
        Witnesses witnesses;
        witnesses.resolve(ctx);
        std::vector<N> guards;
        bool value = false;
        for (const auto& binder : ctx.parts) {
            check_type(binder, context, true);
            const bool fixed = binder.tag == "sort" || binder.tag == "level" || binder.tag == "prop" ||
                               binder.tag == "dict" || binder.tag == "family";
            require(!value || !fixed || binder.tag == "sort", "static binder after value");
            value |= !fixed && binder.tag != "fn" && binder.tag != "pi";
            domain(guards, binder, N{"ref", context.size()});
            context.push_back(binder);
        }
        for (std::size_t i = 0; i < given.parts.size(); ++i) {
            auto& premise = given.parts[i];
            witnesses.resolve(premise);
            definitions.expand(premise, context);
            const bool named = shape(premise, "named", 1);
            if (named) {
                auto body = std::move(premise.parts.front());
                premise = std::move(body);
            }
            check_proposition(premise, context);
            definitions.reflection(premise, context);
            if (named)
                witnesses.known.emplace(i, premise);
        }
        const auto steps = take_steps(law.parts[3]);
        const bool terminal = detail::terminal_edge(law.parts[3]);
        const auto plan = detail::unwrap_projection(law.parts[3], !numeric && !decisions);
        witnesses.resolve(law.parts[2]);
        definitions.expand(law.parts[2], context);
        check_proposition(law.parts[2], context);
        const auto original = ctx.parts.size();
        std::optional<N> declared;
        if (!steps.empty()) {
            declared = law;
            for (const auto& step : steps)
                advance(step, prefix, law, context, witnesses, definitions);
        }
        witnesses.resolve(law.parts[3]);
        for (auto& argument : law.parts[3].parts)
            definitions.expand(argument, context);
        if (read)
            for (auto& term : read->terms) {
                witnesses.resolve(term);
                definitions.expand(term, context);
                read->types.push_back(infer_type(term, context));
            }
        if (read)
            for (auto& sort : read->sorts) {
                witnesses.resolve(sort);
                check_type(sort, context, false);
            }
        definitions.finish();
        if (read) {
            read->statement = std::move(law);
            return SchemaClaim{N{}, std::string{}, P::falsity()};
        }
        if (concluded) {
            instantiate(law, law.parts[3], prefix, concluded);
            return SchemaClaim{std::move(law), std::string{}, P::falsity()};
        }
        // SCHEMA-089, SCHEMA-091. Induction and a premise instance close the
        // claim here, as `assumption` does.
        if (terminal) {
            detail::check_terminal(law.parts[3], context, given.parts, law.parts[2], definitions);
            if (required)
                *required = law.parts[2];
            if (declared) {
                declared->parts[3] = std::move(law.parts[3]);
                law = std::move(*declared);
            }
            return SchemaClaim{std::move(law), identity.finish().to_hex(), P::implication(P::falsity(), P::falsity())};
        }
        if (shape(law.parts[3], "assumption", 0)) {
            // SCHEMA-073. The goal that the steps left is one of the premises.
            // Every lemma was checked as its own claim, so nothing remains.
            require(std::ranges::find(given.parts, law.parts[2]) != given.parts.end(),
                    "goal is not among the premises");
            if (required)
                *required = law.parts[2];
            if (declared) {
                declared->parts[3] = std::move(law.parts[3]);
                law = std::move(*declared);
            }
            return SchemaClaim{std::move(law), identity.finish().to_hex(), P::implication(P::falsity(), P::falsity())};
        }
        const auto& edge = law.parts[3];
        const bool split = detail::split_requested(edge, numeric);
        const bool product = !numeric && edge.tag == "factors";
        const bool reuse = !numeric && edge.tag == "forall_elim" && edge.slot < prefix.size() &&
                           prefix[edge.slot].statement.tag == "law" && prefix[edge.slot].statement.parts.size() == 4 &&
                           prefix[edge.slot].statement.parts[3].tag == "factors";
        auto body = product ? detail::product_goal(context, given.parts, law.parts[2], edge)
                            : (split || shape(edge, "direct", 0) ? law.parts[2] : instantiate(law, edge, prefix));
        if (required)
            *required = body;
        auto [goal, atoms] =
            detail::reconstruct({std::move(context), std::move(guards), given.parts, std::move(body)}, original,
                                {numeric, mixed, decisions, product || reuse, split, congruent}, plan);
        for (std::size_t i = 0; atoms && i <= atoms; ++i)
            goal = P::for_all(Reduction::token(), std::move(goal));
        if (declared) {
            declared->parts[3] = std::move(law.parts[3]);
            law = std::move(*declared);
        }
        return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
    } catch (const Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}
} // namespace

std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                      const std::vector<SchemaClaim>& prefix, SchemaNode* required) {
    return reduce(certificate, prefix, required, nullptr, nullptr);
}

std::expected<SchemaNode, std::string> applied_schema(std::string_view certificate,
                                                      const std::vector<SchemaClaim>& prefix) {
    SchemaNode concluded;
    if (auto claim = reduce(certificate, prefix, nullptr, &concluded, nullptr); !claim)
        return std::unexpected(claim.error());
    return concluded;
}

std::expected<SchemaReading, std::string> expanded_schema(std::string_view certificate,
                                                          const std::vector<SchemaClaim>& prefix,
                                                          std::vector<SchemaNode> terms, std::vector<SchemaNode> sorts,
                                                          std::set<std::size_t> computed) {
    SchemaReading reading{{}, std::move(terms), {}, std::move(sorts), std::move(computed)};
    if (auto claim = reduce(certificate, prefix, nullptr, nullptr, &reading); !claim)
        return std::unexpected(claim.error());
    return reading;
}

std::expected<SchemaNode, std::string> rebase_schema(const SchemaNode& proposition, std::size_t from, std::size_t to,
                                                     const SchemaNode* argument) {
    try {
        return detail::rebase(proposition, from, to, argument);
    } catch (const Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}

detail::ObligationBody detail::checked_leaf(Sequent leaf, std::size_t original, SequentMode mode) {
    auto& [context, guards, hypotheses, body] = leaf;
    for (std::size_t i = original; i < context.size(); ++i)
        domain(guards, context[i], N{"ref", i});
    check_proposition(body, context);
    for (const auto& hypothesis : hypotheses)
        check_proposition(hypothesis, context);
    if (mode.numeric)
        return {observed_goal(context, guards, hypotheses, body, mode.mixed, mode.congruent), 0};
    Reduction reduction;
    reduction.context = std::move(context);
    reduction.decisions = mode.decisions;
    for (const auto& assumption : guards)
        reduction.relations.collect(assumption);
    for (const auto& assumption : hypotheses)
        reduction.relations.collect(assumption);
    for (const auto& assumption : guards)
        reduction.relate(assumption);
    for (const auto& assumption : hypotheses)
        reduction.relate(assumption);
    for (const auto& guard : guards)
        reduction.state(guard);
    for (const auto& hypothesis : hypotheses)
        reduction.state(hypothesis);
    auto goal = reduction.formula(body, true);
    for (const auto& hypothesis : std::views::reverse(hypotheses))
        goal = P::implication(reduction.formula(hypothesis, false), std::move(goal));
    for (const auto& guard : std::views::reverse(guards))
        goal = P::implication(reduction.formula(guard, false), std::move(goal));
    return {std::move(goal), reduction.atoms.size()};
}
} // namespace cppl::artifact
