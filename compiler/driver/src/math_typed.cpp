// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030, SCHEMA-066, SCHEMA-067
#include "math_typed.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using P = kernel::Proposition;
using E = kernel::ProofTerm;
using detail::check;
using detail::reject;

struct Search {
    std::size_t fuel{4096};
    bool introduce_first{};
    std::deque<P> hypotheses;
    std::vector<const P*> active;

    std::optional<E> introduce(const P& premise, const P& goal, std::size_t depth) {
        hypotheses.push_back(premise);
        auto proof = prove(goal, depth + 1);
        hypotheses.pop_back();
        if (proof)
            return E::implication_introduction(premise, std::move(*proof));
        return {};
    }

    // Project from a conjunction, or use an implication only after
    // constructing evidence of its premise in this invocation's context.
    std::optional<E> use(const P& fact, E proof, const P& goal, std::size_t depth, bool eliminate) {
        if (!fuel || depth > 64)
            return {};
        --fuel;
        if (fact == goal)
            return proof;
        if (std::holds_alternative<kernel::Falsity>(fact.node))
            return E::falsity_elimination(std::move(proof));
        if (const auto* both = std::get_if<kernel::And>(&fact.node)) {
            if (auto left =
                    use(*both->left, E::conjunction_elimination(fact, proof, false), goal, depth + 1, eliminate))
                return left;
            return use(*both->right, E::conjunction_elimination(fact, std::move(proof), true), goal, depth + 1,
                       eliminate);
        }
        if (!eliminate)
            return {};
        const bool pending = std::ranges::find(active, &fact) != active.end();
        if (const auto* arrow = std::get_if<kernel::Implies>(&fact.node)) {
            const auto& result = *arrow->conclusion;
            if (result != goal && !std::holds_alternative<kernel::Implies>(result.node) &&
                !std::holds_alternative<kernel::And>(result.node) && !std::holds_alternative<kernel::Or>(result.node) &&
                !std::holds_alternative<kernel::Falsity>(result.node))
                return {};
            active.push_back(&fact);
            // A nested introduction may now supply this premise. On a
            // repeated arrow permit only a hypothesis or its projection,
            // never another recursive search for the same premise.
            auto premise = pending ? lookup(*arrow->premise, depth + 1, false) : prove(*arrow->premise, depth + 1);
            std::optional<E> conclusion;
            if (premise) {
                auto applied = E::implication_elimination(fact, std::move(proof), std::move(*premise));
                conclusion = use(result, std::move(applied), goal, depth + 1, true);
            }
            active.pop_back();
            return conclusion;
        }
        if (pending)
            return {};
        if (const auto* disjunction = std::get_if<kernel::Or>(&fact.node)) {
            // Both implications start in the original environment. The
            // split itself remains in scope but cannot trigger a cycle.
            active.push_back(&fact);
            auto left = introduce(*disjunction->left, goal, depth + 1);
            auto right = left ? introduce(*disjunction->right, goal, depth + 1) : std::nullopt;
            active.pop_back();
            if (left && right)
                return E::disjunction_elimination(fact, std::move(proof), std::move(*left), std::move(*right));
        }
        return {};
    }

    std::optional<E> lookup(const P& goal, std::size_t depth, bool eliminate) {
        for (std::size_t i = hypotheses.size(); i > 0 && fuel; --i) {
            auto p = E::hypothesis({static_cast<std::uint32_t>(hypotheses.size() - i)});
            if (auto found = use(hypotheses[i - 1], std::move(p), goal, depth + 1, eliminate))
                return found;
        }
        return {};
    }

    std::optional<E> prove(const P& goal, std::size_t depth = 0) {
        if (!fuel || depth > 96)
            return {};
        --fuel;
        if (const auto* all = std::get_if<kernel::Forall>(&goal.node)) {
            if (auto body = prove(*all->body, depth + 1))
                return E::forall_introduction(all->binder, std::move(*body));
            return {};
        }
        // A choice produces two implications. Introduce their guards
        // before exploring unrelated instances of a reflected decision.
        for (const bool eliminate : {false, true}) {
            if (eliminate && introduce_first &&
                (std::holds_alternative<kernel::Implies>(goal.node) || std::holds_alternative<kernel::And>(goal.node)))
                break;
            if (auto found = lookup(goal, depth, eliminate))
                return found;
        }
        if (const auto* arrow = std::get_if<kernel::Implies>(&goal.node))
            return introduce(*arrow->premise, *arrow->conclusion, depth);
        if (const auto* both = std::get_if<kernel::And>(&goal.node)) {
            if (auto left = prove(*both->left, depth + 1))
                if (auto right = prove(*both->right, depth + 1))
                    return E::conjunction_introduction(std::move(*left), std::move(*right));
        }
        if (const auto* either = std::get_if<kernel::Or>(&goal.node)) {
            if (auto left = prove(*either->left, depth + 1))
                return E::disjunction_introduction(std::move(*left), false);
            if (auto right = prove(*either->right, depth + 1))
                return E::disjunction_introduction(std::move(*right), true);
        }
        return {};
    }
};

bool structural(const Node& n) {
    if (n.form == Form::Binary && n.text != "==" && n.text != "!=" && n.text != "&&" && n.text != "||" &&
        n.text != "==>" && n.text != "->" && n.text != "<==>" && n.text != "<" && n.text != "<=" && n.text != ">" &&
        n.text != ">=" && n.text != "+" && n.text != "-" && n.text != "*")
        return false;
    if (n.form == Form::Type && n.text != "@Fn" && n.text != "@Type" && n.text != "@Prop" && n.text != "@N" &&
        n.text != "@Z" && n.text != "@Level" && n.text != "@Instance" && n.text != "@Seq" && n.text != "@Map" &&
        n.text != "@Set" && n.text != "@Fin" && n.text != "@Sized" && n.text != "@Subtype" && n.text != "@Sigma" &&
        n.text != "@Family" && n.text != "@Pi")
        return false;
    if (n.form == Form::Apply && n.text.starts_with("@") && n.text != "@N" && n.text != "@Z")
        return false;
    return std::ranges::all_of(n.parts, structural);
}

bool numeric(const N& n) {
    return n.tag == "add" || n.tag == "sub" || n.tag == "mul" || n.tag == "le" ||
           (detail::model_operation(n.tag) && n.tag != "contains") || std::ranges::any_of(n.parts, numeric);
}

// SPEC: SCHEMA-023, SCHEMA-063. Propose only a dictionary, field
// ordinals and premise references. The artifact reader reconstructs
// the equations and both sides of the claimed permutation.
std::optional<N> product_edge(const N& law, const std::vector<artifact::SchemaClaim>& prefix) {
    const auto& given = law.parts[1].parts;
    if (given.size() < 4 || law.parts[2].tag != "eq" || law.parts[3].tag != "direct")
        return {};
    std::size_t trials = 0;
    for (const auto& premise : given) {
        const auto& p = premise.tag == "named" ? premise.parts.front() : premise;
        if (p.tag != "all" || p.parts[1].tag != "eq")
            continue;
        const auto& lhs = p.parts[1].parts[0];
        if (lhs.tag != "invoke" || lhs.parts.size() != 3 || lhs.parts[1].tag != "member")
            continue;
        const auto& unit = lhs.parts[1];
        const auto try_edge = [&](N action) -> std::optional<N> {
            if (trials >= 16)
                return {};
            ++trials;
            N edge{"factors",
                   lhs.slot,
                   {N{"operation", lhs.parts[0].slot}, N{"neutral", unit.parts[0].slot}, std::move(action)}};
            auto candidate = law;
            candidate.parts[3] = edge;
            const auto schema = artifact::encode_schema(candidate);
            if (!schema.empty() && artifact::reduce_schema(schema, prefix))
                return edge;
            return {};
        };
        std::vector<N> insertions;
        for (std::size_t i = 0; i < given.size(); ++i) {
            const auto& fact = given[i].tag == "named" ? given[i].parts[0] : given[i];
            if (fact.tag == "eq" && fact.parts[1] == unit)
                insertions.push_back({"insert", i});
            if (fact.tag == "all" && fact.parts[1].tag == "eq" && fact.parts[1].parts[1] == unit) {
                const auto& call = fact.parts[1].parts[0];
                if (call.tag == "invoke" && call.parts.size() == 3 && call.parts[1] == N{"nat_lit"})
                    if (auto edge = try_edge({"iterate", call.parts[0].slot}))
                        return edge;
            }
        }
        for (const auto& a : insertions)
            for (const auto& b : insertions)
                if (auto edge = try_edge({"balance", 0, {a, b}}))
                    return edge;
    }
    return {};
}

bool conditional(const N& n) {
    return n.tag == "choice" || std::ranges::any_of(n.parts, conditional);
}

bool has_decision(const N& n) {
    return n.tag == "choice" || (n.tag == "iff" && n.parts.size() == 2 && n.parts.front().tag == "holds") ||
           std::ranges::any_of(n.parts, has_decision);
}

bool includes_finite(const N& n) {
    return n.tag == "fin" || std::ranges::any_of(n.parts, includes_finite);
}

bool includes_pair(const N& n) {
    return n.tag == "sigma" || std::ranges::any_of(n.parts, includes_pair);
}

bool includes_existential(const N& n) {
    return n.tag == "some" || std::ranges::any_of(n.parts, includes_existential);
}

bool quantified(const N& n) {
    return n.tag == "all" || n.tag == "some" || std::ranges::any_of(n.parts, quantified);
}

bool quantifies_finite(const N& n) {
    if ((n.tag == "all" || n.tag == "some") && n.parts.size() == 2 && n.parts[0].tag == "fin")
        return true;
    return std::ranges::any_of(n.parts, quantifies_finite);
}

bool witness_search(const N& goal) {
    if (goal.tag == "all" || goal.tag == "imp")
        return witness_search(goal.parts.back());
    if (goal.tag != "some")
        return false;
    const auto& domain = goal.parts.front();
    return domain.tag == "natural" || (domain.tag == "fin" && domain.parts.front() != N{"nat_lit"});
}

bool mixed_signature(const N& binder) {
    if (binder.tag != "fn")
        return false;
    bool has_scalar = false;
    bool has_opaque = false;
    for (std::size_t i = 0; i + 1 < binder.parts.size(); ++i) {
        const auto& tag = binder.parts[i].tag;
        if (tag == "integer" || tag == "natural" || tag == "boolean")
            has_scalar = true;
        else
            has_opaque = true;
    }
    return has_scalar && has_opaque;
}

bool collection_goal(const N& goal, const N& context) {
    if (goal.tag != "eq" && goal.tag != "heq")
        return false;
    for (const auto& operand : goal.parts) {
        if (operand.tag != "ref" || operand.slot >= context.parts.size())
            continue;
        const auto& carrier = context.parts[operand.slot].tag;
        if (carrier == "seq" || carrier == "sized" || carrier == "map" || carrier == "set")
            return true;
    }
    return false;
}

struct Helpers {
    TypedLaws& unit;
    std::map<std::string, std::size_t> slots{};
    N declarations{"definitions"};
    std::size_t depth{};
    std::size_t instances{};
};

struct Encode {
    Helpers* helpers{};
    detail::Scope names;
    std::map<std::string, std::size_t> slots;
    const std::map<std::string, const Node*>* structures{};
    std::map<std::string, const Node*> dictionaries;
    std::map<std::string, std::size_t> witnesses;
    std::map<std::string, std::size_t> cases;
    std::map<std::string, std::size_t> parameters;
    std::map<std::string, std::vector<std::string>> families;
    std::size_t index(const Node& n) const {
        const auto it = slots.find(n.text);
        check(it != slots.end(), n, "unknown typed Law binder");
        return it->second;
    }

    static std::size_t number(const Node& n) {
        std::size_t value{};
        const auto* end = n.text.data() + n.text.size();
        const auto parsed = std::from_chars(n.text.data(), end, value);
        check(n.form == Form::Number && parsed.ptr == end && parsed.ec == std::errc{}, n, "invalid typed numeral");
        return value;
    }

    static std::size_t numeral(const Node& n) {
        const auto value = number(n);
        check(value <= 255, n, "invalid universe level");
        return value;
    }

    N argument(const Node& n, const std::string& kind) {
        if (kind == "@Type")
            return type(n);
        if (kind == "@Level" && n.form == Form::Number)
            return {"numeral", numeral(n)};
        return expr(n);
    }

    Encode closed_scope() const {
        Encode scope;
        scope.helpers = helpers;
        scope.structures = structures;
        return scope;
    }

    N telescope(const Node& params) {
        check(!params.parts.empty() && params.parts.size() <= 64, params, "expected a nonempty parameter telescope");
        N signature{"telescope"};
        for (const auto& formal : params.parts)
            signature.parts.push_back(bind(formal));
        return signature;
    }

    N type(const Node& n) {
        if (n.form == Form::Name && helpers && helpers->unit.inductives.contains(n.text)) {
            const auto& [position, decl] = helpers->unit.inductives.at(n.text);
            check(!slots.contains(n.text) && decl->parts.size() <= 128, n, "invalid nominal type");
            helpers->unit.used_definitions.insert(position);
            N data{"data", 0, {N{"name_" + n.text}}};
            for (const auto& ctor : decl->parts)
                data.parts.push_back({"variant", ctor.parts.size(), {N{"name_" + ctor.text}}});
            return data;
        }
        if (n.form == Form::Apply) {
            check(families.contains(n.text) && n.parts.size() == 1, n, "expected a type family");
            const auto& kinds = families.at(n.text);
            check(n[0].form == Form::List && n[0].parts.size() == kinds.size(), n, "family application arity");
            N instance{"fiber", index(n)};
            for (std::size_t i = 0; i < kinds.size(); ++i)
                instance.parts.push_back(argument(n[0][i], kinds[i]));
            return instance;
        }
        if (n.text == "@Family" && n.parts.size() == 2) {
            auto scope = closed_scope();
            auto signature = scope.telescope(n[0]);
            return {"family", 0, {std::move(signature), scope.type(n[1])}};
        }
        if (n.text == "@Family")
            return {"family", 0, {type(n[0])}};
        if (n.text == "@Pi") {
            N signature{"pi"};
            auto scoped = *this;
            for (const auto& formal : n[0].parts) {
                signature.parts.push_back(scoped.type(formal[0]));
                detail::bind_name(scoped.names, formal, {});
                scoped.parameters.emplace(formal.text, scoped.parameters.size());
            }
            signature.parts.push_back(scoped.type(n[1]));
            return signature;
        }
        if (n.text == "@Fin")
            return {"fin", 0, {expr(n[0])}};
        if (n.text == "@Sized")
            return {"sized", 0, {type(n[0]), expr(n[1])}};
        if (n.text == "@Seq" || n.text == "@Set")
            return {n.text == "@Seq" ? "seq" : "set", 0, {type(n[0])}};
        if (n.text == "@Map")
            return {"map", 0, {type(n[0]), type(n[1])}};
        if (n.text == "@Subtype" || n.text == "@Sigma") {
            check(n[0].parts.size() == 1, n, "expected one domain binder");
            auto scoped = *this;
            const auto& param = n[0][0];
            auto domain = type(param[0]);
            detail::bind_name(scoped.names, param, {});
            scoped.parameters.emplace(param.text, 0);
            return {n.text == "@Subtype" ? "subtype" : "sigma",
                    0,
                    {domain, n.text == "@Subtype" ? scoped.expr(n[1]) : scoped.type(n[1])}};
        }
        if (n.text == "@Fn") {
            N fn{"fn"};
            for (const auto& part : n.parts)
                fn.parts.push_back(type(part));
            return fn;
        }
        if (n.text == "@Level")
            return {"level"};
        if (n.text == "@Type") {
            N level{"sort"};
            for (const auto& part : n.parts) {
                if (part.form == Form::Name)
                    level.parts.push_back({"base", index(part)});
                else {
                    const auto delta = numeral(part);
                    check(delta <= 255 - level.slot, n, "universe level overflow");
                    level.slot += delta;
                }
            }
            return level;
        }
        if (n.text == "@Prop")
            return {"prop"};
        if (n.text == "@N")
            return {"natural"};
        if (n.text == "@Z")
            return {"integer"};
        if (n.text == "bool")
            return {"boolean"};
        check(n.form == Form::Name, n, "expected a type slot");
        if (parameters.contains(n.text))
            return {"local", parameters.at(n.text)};
        return {"rigid", index(n)};
    }

    N bind(const Node& binder) {
        const auto& spec = binder[0];
        N t;
        if (spec.text == "@Instance") {
            check(structures && structures->contains(spec[0].text), spec, "missing structure declaration");
            const auto& decl = *structures->at(spec[0].text);
            dictionaries.emplace(binder.text, &decl);
            check(helpers && helpers->depth < 32 && ++helpers->instances <= 128, spec, "structure expansion limit");
            ++helpers->depth;
            auto fields = closed_scope();
            t = N{"dict", 0, {N{"name_" + decl.text}}};
            if (decl[0].form == Form::List) {
                check(spec.parts.size() == decl[0].parts.size() + 1, spec, "structure application arity");
                auto signature = fields.telescope(decl[0]);
                N args{"actuals"};
                for (std::size_t i = 0; i < decl[0].parts.size(); ++i)
                    args.parts.push_back(argument(spec[i + 1], decl[0][i][0].text));
                t.parts.push_back({"parameters", 0, {std::move(signature), std::move(args)}});
            } else {
                check(spec.parts.size() == 2, spec, "structure application arity");
                t.parts.push_back(type(spec[1]));
                detail::bind_name(fields.names, decl[0], {});
                fields.slots.emplace(decl[0].text, 0);
            }
            for (std::size_t i = 1; i < decl.parts.size(); ++i) {
                const auto& field = decl[i];
                detail::bind_name(fields.names, field, {});
                t.parts.push_back({"field", 0, {N{"name_" + field.text}, fields.type(field[0])}});
            }
            --helpers->depth;
        } else {
            t = type(spec);
        }
        detail::bind_name(names, binder, {});
        if (spec.text == "@Family") {
            auto& kinds = families[binder.text];
            if (spec[0].form == Form::List) {
                for (const auto& parameter : spec[0].parts)
                    kinds.push_back(parameter[0].text);
            } else
                kinds.push_back(spec[0].text);
        }
        slots.emplace(binder.text, slots.size());
        return t;
    }

    N definition(const Node& n) {
        const auto& [position, decl] = helpers->unit.definitions.at(n.text);
        if (!helpers->slots.contains(n.text)) {
            check(helpers->depth < 32 && helpers->slots.size() < 64, n, "definition depth or size limit");
            ++helpers->depth;
            Encode local;
            local.structures = structures;
            local.helpers = helpers;
            N context{"context"};
            for (const auto& formal : (*decl)[0].parts)
                context.parts.push_back(local.bind(formal));
            N entry{"definition",
                    0,
                    {N{"name_" + n.text}, std::move(context), local.type((*decl)[1]), local.expr((*decl)[2])}};
            --helpers->depth;
            helpers->unit.used_definitions.insert(position);
            helpers->slots.emplace(n.text, helpers->declarations.parts.size());
            helpers->declarations.parts.push_back(std::move(entry));
        }
        N use{"use", helpers->slots.at(n.text)};
        for (const auto& argument : n[0].parts) {
            if (argument.form == Form::Type || argument.text == "bool" ||
                helpers->unit.inductives.contains(argument.text))
                use.parts.push_back(type(argument));
            else if (argument.form == Form::Number)
                use.parts.push_back({"numeral", numeral(argument)});
            else
                use.parts.push_back(expr(argument));
        }
        return use;
    }

    N expr(const Node& n) {
        if (n.form == Form::Apply && n.text == "branch") {
            const auto& args = n[0];
            check(!names.contains(n.text) && args.parts.size() == 4 && args[1].form == Form::Name, n,
                  "expected branch proof binder");
            auto guard = expr(args[0]);
            auto scoped = *this;
            detail::bind_name(scoped.names, args[1], {});
            scoped.cases.emplace(args[1].text, cases.size());
            return {"branch", 0, {std::move(guard), scoped.expr(args[2]), scoped.expr(args[3])}};
        }
        if ((n.form == Form::Name || n.form == Form::Apply) && helpers && helpers->unit.constructors.contains(n.text)) {
            const auto& [parent, ordinal] = helpers->unit.constructors.at(n.text);
            const bool field = !(*parent)[ordinal].parts.empty();
            check(!names.contains(n.text) &&
                      (field ? n.form == Form::Apply && n[0].parts.size() == 1 : n.form == Form::Name),
                  n, "constructor arity mismatch");
            N result{"ctor", ordinal, {type(Node{Form::Name, parent->text, n.line})}};
            if (field)
                result.parts.push_back(expr(n[0][0]));
            return result;
        }
        if (n.form == Form::Match) {
            N result{"match", 0, {expr(n[0])}};
            for (std::size_t i = 1; i < n.parts.size(); ++i) {
                auto scoped = *this;
                const auto& arm = n[i];
                check(helpers && helpers->unit.constructors.contains(arm.text), arm, "unknown match constructor");
                const auto ordinal = helpers->unit.constructors.at(arm.text).second;
                const bool field = arm.parts.size() == 2;
                if (field) {
                    check(!helpers->unit.constructors.contains(arm[0].text) &&
                              !helpers->unit.inductives.contains(arm[0].text),
                          arm, "ambiguous pattern binder");
                    detail::bind_name(scoped.names, arm[0], {});
                    scoped.slots.emplace(arm[0].text, scoped.slots.size());
                }
                result.parts.push_back(
                    {field ? "step" : "arm", ordinal, {N{"name_" + arm.text}, scoped.expr(arm.parts.back())}});
            }
            return result;
        }
        if (n.form == Form::Apply && helpers && helpers->unit.definitions.contains(n.text))
            return definition(n);
        if (n.form == Form::Conditional)
            return {"choice", 0, {expr(n[0]), expr(n[1]), expr(n[2])}};
        if (n.form == Form::Family) {
            if (n[0].parts.size() > 1 ||
                (n[0].parts.size() == 1 && (n[0][0][0].text != "@Type" && n[0][0][0].text != "@N"))) {
                auto scope = closed_scope();
                auto signature = scope.telescope(n[0]);
                return {"family_body", 0, {std::move(signature), scope.type(n[1])}};
            }
            check(n[0].parts.size() == 1, n, "expected one family index");
            const auto& formal = n[0][0];
            auto scoped = *this;
            detail::bind_name(scoped.names, formal, {});
            scoped.parameters.emplace(formal.text, 0);
            return {"family_body", 0, {type(formal[0]), scoped.type(n[1])}};
        }
        if (n.form == Form::Forall || n.form == Form::Exists || n.form == Form::Lambda) {
            const auto prior = *this;
            std::vector<N> types;
            check(!n[0].parts.empty(), n, "empty mathematical binding list");
            for (const auto& binder : n[0].parts)
                types.push_back(bind(binder));
            auto body = expr(n[1]);
            *this = prior;
            if (n.form == Form::Lambda)
                return {"lambda", 0, {N{"params", 0, std::move(types)}, std::move(body)}};
            for (auto& type : std::views::reverse(types))
                body = N{n.form == Form::Forall ? "all" : "some", 0, {std::move(type), std::move(body)}};
            return body;
        }
        if (n.form == Form::Name) {
            if (n.text == "true")
                return {"top"};
            if (n.text == "false")
                return {"bottom"};
            if (parameters.contains(n.text))
                return {"local", parameters.at(n.text)};
            return {"ref", index(n)};
        }
        if (n.form == Form::Member) {
            const auto found = dictionaries.find(n.text);
            check(found != dictionaries.end(), n, "expected a dictionary");
            const auto& decl = *found->second;
            std::size_t i = 1;
            while (i < decl.parts.size() && decl[i].text != n[0].text)
                ++i;
            check(i < decl.parts.size(), n[0], "unknown structure field");
            N value{n.parts.size() == 1 ? "member" : "invoke", index(n), {N{"field_at", i - 1}}};
            if (n.parts.size() == 2)
                for (const auto& arg : n[1].parts)
                    value.parts.push_back(expr(arg));
            return value;
        }
        if (n.form == Form::Apply && (n.text == "@N" || n.text == "@Z"))
            return {n.text == "@N" ? "nat_lit" : "int_lit", number(n[0])};
        if (n.form == Form::Apply &&
            (n.text == "value" || n.text == "size" || n.text == "at" || n.text == "transport" ||
             detail::model_operation(n.text) || n.text == "heq" || n.text == "fst" || n.text == "snd" ||
             n.text == "up" || n.text == "down" || n.text == "holds" || n.text == "decide" || n.text == "toInt")) {
            check(!slots.contains(n.text) && !parameters.contains(n.text), n, "ambiguous intrinsic");
            N node{n.text};
            for (const auto& arg : n[0].parts) {
                if (node.parts.size() == 2 && (n.text == "at" || n.text == "transport")) {
                    check(arg.form == Form::Name && (witnesses.contains(arg.text) || cases.contains(arg.text)), arg,
                          "missing lexical witness");
                    node.parts.push_back(cases.contains(arg.text) ? N{"case_witness", cases.at(arg.text)}
                                                                  : N{"witness", witnesses.at(arg.text)});
                } else if (!node.parts.empty() && (n.text == "up" || n.text == "down"))
                    node.parts.push_back({"numeral", numeral(arg)});
                else
                    node.parts.push_back(expr(arg));
            }
            return node;
        }
        if (n.form == Form::Apply && structures && structures->contains(n.text)) {
            N record{"record", 0, {N{"name_" + n.text}}};
            for (const auto& arg : n[0].parts)
                record.parts.push_back(expr(arg));
            return record;
        }
        if (n.form == Form::Apply) {
            N call{"call", index(n)};
            for (const auto& arg : n[0].parts)
                call.parts.push_back(expr(arg));
            return call;
        }
        if (n.form == Form::Unary && n.text == "!")
            return {"imp", 0, {expr(n[0]), N{"bottom"}}};
        if (n.form == Form::Unary && n.text == "-")
            return {"sub", 0, {N{"int_lit"}, expr(n[0])}};
        check(n.form == Form::Binary, n, "unsupported typed expression");
        auto a = expr(n[0]);
        auto b = expr(n[1]);
        if (n.text == "!=")
            return {"imp", 0, {N{"eq", 0, {a, b}}, N{"bottom"}}};
        if (n.text == "==")
            return {"eq", 0, {a, b}};
        if (n.text == "<" || n.text == "<=")
            return {n.text == "<" ? "lt" : "le", 0, {a, b}};
        if (n.text == ">" || n.text == ">=")
            return {n.text == ">" ? "lt" : "le", 0, {b, a}};
        if (n.text == "+")
            return {"add", 0, {a, b}};
        if (n.text == "-")
            return {"sub", 0, {a, b}};
        if (n.text == "*")
            return {"mul", 0, {a, b}};
        if (n.text == "<==>")
            return {"iff", 0, {a, b}};
        if (n.text == "&&")
            return {"and", 0, {a, b}};
        if (n.text == "||")
            return {"or", 0, {a, b}};
        check(n.text == "==>" || n.text == "->", n, "expected logical implication");
        return {"imp", 0, {a, b}};
    }
};
bool local(const frontend::Syntax& syntax, std::size_t offset) {
    for (const auto& scope : syntax.namespaces)
        if (scope.body.offset <= offset && offset < scope.body.end() &&
            std::ranges::any_of(scope.path, [](const auto& step) { return step.name.empty(); }))
            return true;
    return false;
}

void import_candidate(obligations::Obligation& law, const obligations::ImportedLaw& candidate) {
    auto doc = artifact::read_evidence(candidate.record.evidence);
    if (!doc || doc->kernel != kernel::kKernelVersion || doc->core != kernel::kFormalCoreVersion ||
        !doc->definitions.empty() || doc->obligations.size() != 1)
        throw ProofFailure("invalid typed Law interface evidence");
    auto& entry = doc->obligations.front();
    // reduce_schema has already reconstructed the typed declaration
    // against this unit's prefix. The kernel still checks the candidate.
    if (entry.schema != law.schema || entry.id != artifact::schema_id(law.schema, law.id.digest.to_hex()) ||
        entry.subject != candidate.record.name || entry.origin != "law proposition" || !entry.premises.empty() ||
        entry.goal != law.goal || !entry.proof ||
        (!law.schema.starts_with("schema1 (numeric ") && !artifact::uniform_schema_proof(law.goal, *entry.proof)))
        throw ProofFailure("typed Law interface does not match local declaration");
    law.schema_origin = candidate.origin;
    law.evidence = std::move(entry.proof);
}
} // namespace

TypedLaws::TypedLaws(const frontend::Syntax& syntax, const obligations::Imports* imports) : source_syntax(syntax) {
    if (imports)
        for (const auto& candidate : imports->laws)
            candidates.emplace(candidate.record.statement.to_hex(), &candidate);
}

void TypedLaws::remember_definition(std::size_t index, const Node& definition) {
    if (structural(definition))
        definitions.emplace(definition.text, std::pair{index, &definition});
}

bool TypedLaws::accepts(const Node& law, const frontend::ProofDeclaration* proof) const {
    if (law.form != Form::Schema)
        return false;
    if (proof && proof->statements.size() == 1 && positions.contains(proof->statements.front().reference))
        return true;
    const auto uses = [&](const auto& self, const Node& n) -> bool {
        if (n.form == Form::Type && n.text == "@Fin")
            return true;
        if (n.form == Form::Apply && (definitions.contains(n.text) || n.text == "branch"))
            return true;
        if ((n.form == Form::Name || n.form == Form::Apply) &&
            (inductives.contains(n.text) || constructors.contains(n.text)))
            return true;
        return std::ranges::any_of(n.parts, [&](const Node& part) { return self(self, part); });
    };
    return structural(law) &&
           (uses(uses, law) || std::ranges::any_of(law[1].parts, [](const Node& n) { return !n.text.empty(); }) ||
            std::ranges::any_of(law[0].parts, [](const Node& n) {
                return n[0].text == "@Type" || n[0].text == "@Fn" || n[0].text == "@Prop" || n[0].text == "@Level" ||
                       n[0].text == "@Seq" || n[0].text == "@Map" || n[0].text == "@Set" || n[0].text == "@Instance" ||
                       n[0].text == "@Fin" || n[0].text == "@Sized" || n[0].text == "@Sigma" ||
                       n[0].text == "@Subtype" || n[0].text == "@Family" || n[0].text == "@Pi";
            }));
}

void TypedLaws::add(const frontend::TokenStream& stream, const Node& law, const frontend::ProofDeclaration* proof,
                    const source::SourceLocation& location, source::ByteSpan& span,
                    std::vector<obligations::Obligation>& obligations) {
    check(structural(law), law, "unsupported expression in typed Law application");
    Encode encoder;
    Helpers helpers{*this};
    encoder.helpers = &helpers;
    encoder.structures = &structures;
    N context{"context"}, given{"given"}, edge{"direct"};
    for (const auto& binder : law[0].parts) {
        check(binder.text != law.text, binder, "binder shadows Law name");
        context.parts.push_back(encoder.bind(binder));
    }
    for (const auto& premise : law[1].parts) {
        auto condition = encoder.expr(premise[0]);
        if (!premise.text.empty()) {
            detail::bind_name(encoder.names, premise, {});
            encoder.witnesses.emplace(premise.text, given.parts.size());
            condition = N{"named", 0, {condition}};
        }
        given.parts.push_back(std::move(condition));
    }
    auto goal = encoder.expr(law[2]);
    if (proof) {
        const auto& steps = proof->statements;
        check(steps.size() == 1 && steps[0].kind == frontend::ProofStatementKind::Exact &&
                  steps[0].evidence_scope.empty(),
              law, "expected exact with an earlier parametric Law");
        const auto& step = steps[0];
        const auto it = positions.find(step.reference);
        check(it != positions.end(), law, "incompatible parametric Law application");
        const auto& prior = claims.at(it->second);
        edge = N{"forall_elim", it->second, {N{"d" + prior.identity}}};
        if (step.arguments.empty()) {
            for (std::size_t i = 0; i < context.parts.size(); ++i)
                if (context.parts[i].tag != "sort")
                    edge.parts.push_back({"ref", i});
        } else {
            for (const auto& arg : step.arguments) {
                const auto actual = parse_argument(stream.spelling(arg.span));
                if (actual.form == Form::Number)
                    edge.parts.push_back({"numeral", Encode::numeral(actual)});
                else if (actual.form == Form::Type || actual.text == "bool" || inductives.contains(actual.text))
                    edge.parts.push_back(encoder.type(actual));
                else {
                    check(structural(actual), actual, "unsupported mathematical argument");
                    if (actual.form == Form::Name && actual.text != "true" && actual.text != "false")
                        check(encoder.slots.contains(actual.text) || constructors.contains(actual.text), actual,
                              "expected a bound parametric argument");
                    edge.parts.push_back(encoder.expr(actual));
                }
            }
        }
        check(proof->body.offset == span.end() && proof->body.end() <= stream.text().size(), law,
              "parametric proof span mismatch");
        span.length += proof->body.length;
        check(!stream.spelling(span).contains('#'), law, "directive inside a parametric proof");
    }
    obligations::Obligation result;
    result.subject = law.text;
    result.range = {location, span};
    N statement{"law", 0, {context, given, goal, edge}};
    if (!helpers.declarations.parts.empty())
        statement.parts.push_back(std::move(helpers.declarations));
    // Arithmetic in the bound alone does not make an arbitrary
    // predicate on finite indices into a scalar predicate.
    // At an exact application the only finite domain may occur in a
    // prerequisite of the earlier Law, even with no index at the call.
    const bool finite =
        includes_finite(statement) || (edge.tag == "forall_elim" && claims.at(edge.slot).statement.tag == "law" &&
                                       quantifies_finite(claims.at(edge.slot).statement.parts.at(1)));
    if (auto planned = product_edge(statement, claims))
        statement.parts[3] = std::move(*planned);
    const bool product =
        statement.parts[3].tag == "factors" || (edge.tag == "forall_elim" && claims[edge.slot].statement.tag == "law" &&
                                                claims[edge.slot].statement.parts[3].tag == "factors");
    const bool arithmetic = !product && numeric(statement) && !collection_goal(goal, context);
    if (arithmetic && !finite && !conditional(statement)) {
        statement.tag = "numeric";
        statement.slot = std::ranges::any_of(context.parts, mixed_signature) ? 1 : 0;
    }
    result.local_schema =
        local(source_syntax, span.offset) || (edge.tag == "forall_elim" && obligations.at(edge.slot).local_schema);
    N required;
    auto prepare = [&](bool trial = false) -> std::expected<artifact::SchemaClaim, std::string> {
        auto schema = artifact::encode_schema(statement);
        if (trial && (schema.empty() || schema.size() > available))
            return std::unexpected("typed Law reduction limit");
        check(!schema.empty() && schema.size() <= available, law, "typed Law reduction limit");
        auto claim = artifact::reduce_schema(schema, claims, required.tag.empty() ? &required : nullptr);
        if (trial && !claim)
            return claim;
        // PROOFFAIL-001. These failures occur after checking the typed
        // proposition. They leave the proof obligation unresolved.
        if (!claim && (claim.error() == "typed atom limit" || claim.error() == "quantified reduction limit" ||
                       claim.error() == "expected a scalar observation" ||
                       claim.error() == "expected scalar finite index property" ||
                       claim.error() == "expected scalar natural witness property" ||
                       claim.error() == "unproved non-scalar observation equality" ||
                       claim.error() == "expected a scalar proposition under observation"))
            throw ProofFailure("typed Law is not proven (" + claim.error() + ")");
        if (!claim)
            reject(law, claim.error());
        result.schema = std::move(schema);
        result.goal = claim->goal;
        source::Hasher identity;
        identity.update_field(kernel::kKernelVersion);
        identity.update_field(kernel::kFormalCoreVersion);
        identity.update_field(result.schema);
        result.id = {identity.finish()};
        const auto candidate = candidates.find(claim->identity);
        if (!result.local_schema && candidate != candidates.end())
            import_candidate(result, *candidate->second);
        else if (statement.tag == "law") {
            result.evidence = Search{}.prove(result.goal);
            if (!result.evidence && (statement.slot == 1 || statement.parts[3].tag == "focus"))
                result.evidence = Search{.introduce_first = true}.prove(result.goal);
        }
        return claim;
    };
    const bool selectable = statement.tag == "law" && !product && quantified(statement);
    auto claim = prepare(selectable);
    // SCHEMA-006. Match against the checked expansion, including named
    // properties. An empty selection avoids enumerating the entire product
    // of instantiations just to recover the normalized statement.
    if (!claim && (claim.error() == "typed atom limit" || claim.error() == "quantified reduction limit")) {
        statement.parts[3] = N{"focus", 0, {edge}};
        claim = prepare(true);
        if (!result.evidence)
            statement.parts[3] = edge;
    }
    if (!claim)
        claim = prepare();
    // Keep the original sequent and its proof identity whenever it works.
    // Splitting a choice only in positive position can lose an opaque
    // equation that previously matched a local hypothesis.
    if (statement.tag == "law" && !result.evidence && has_decision(claim->statement)) {
        statement.slot = 1;
        claim = prepare();
    }
    if (!product && finite && statement.tag == "law" && !result.evidence &&
        (edge.tag == "forall_elim" || quantifies_finite(claim->statement))) {
        const auto previous = statement.slot;
        statement.slot = 0;
        statement.parts[3] = N{"finite", 0, {edge}};
        auto projected = prepare(true);
        if (!projected || !result.evidence) {
            statement.parts[3] = N{"finite_unit", 0, {edge}};
            projected = prepare(true);
        }
        if (projected && result.evidence)
            claim = std::move(projected);
        else {
            statement.parts[3] = edge;
            statement.slot = previous;
        }
    }
    const auto project = [&](N proposal) {
        if (proposal.tag.empty())
            return;
        const auto previous = statement.slot;
        statement.slot = 0;
        statement.parts[3] = std::move(proposal);
        auto projected = prepare(true);
        if (projected && result.evidence)
            claim = std::move(projected);
        else {
            statement.parts[3] = edge;
            statement.slot = previous;
        }
    };
    if (!product && statement.tag == "law" && !result.evidence && includes_pair(statement))
        project(N{"components", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence && includes_existential(statement))
        project(N{"unpack", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence && (quantified(goal) || edge.tag == "forall_elim"))
        project(N{"branches", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence &&
        (includes_existential(statement) || edge.tag == "forall_elim")) {
        for (const auto& call : witness_calls(context, goal)) {
            project(N{"supply", 0, {edge, call}});
            if (result.evidence)
                break;
        }
    }
    if (!product && statement.tag == "law" && !result.evidence &&
        (quantified(statement) || edge.tag == "forall_elim")) {
        project(N{"combined", 0, {edge}});
        if (!result.evidence && finite)
            project(N{"combined", 1, {edge}});
        if (!result.evidence && edge.tag == "direct" && includes_existential(goal)) {
            auto plan = branch_calls(context, goal, edge);
            if (plan.parts.size() > 1) {
                project(plan);
                if (!result.evidence && finite) {
                    plan.slot = 1;
                    project(std::move(plan));
                }
            }
        }
    }
    if (selectable && !result.evidence) {
        project(select_instances(claim->statement, edge, required, false));
        if (!result.evidence && required.tag == "and")
            project(select_instances(claim->statement, edge, required, true));
    }
    if (statement.tag == "law" && !result.evidence &&
        (arithmetic || (edge.tag == "direct" && (witness_search(goal) || (finite && goal.tag == "lt"))))) {
        statement.tag = "numeric";
        statement.slot = std::ranges::any_of(context.parts, mixed_signature) ? 1 : 0;
        claim = prepare();
    }
    if (statement.tag == "law" && !result.evidence && edge.tag == "direct" && !inductives.empty()) {
        // A written exact edge must survive even if case analysis alone
        // could prove the requested conclusion.
        statement.parts[3].tag = "cases";
        claim = prepare();
    }
    available -= result.schema.size();
    if (statement.tag == "law" && !result.evidence) {
        auto reason = std::string("typed Law is not proven");
        if (goal.tag == "all" || goal.tag == "some")
            reason += " (quantified parametric goal)";
        if (std::ranges::any_of(context.parts, [](const auto& t) { return t.tag == "prop"; }))
            reason += " (unsupported universal parameter decision)";
        throw ProofFailure(reason);
    }
    check(positions.emplace(law.text, claims.size()).second, law, "ambiguous parametric Law name");
    claims.push_back(std::move(*claim));
    obligations.push_back(std::move(result));
}
} // namespace cppl::driver::math
