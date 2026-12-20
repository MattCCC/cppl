// SPEC: SCHEMA-001 to SCHEMA-004, SCHEMA-066, SCHEMA-067
#include "math_typed.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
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
#include <map>
#include <optional>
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
    std::deque<P> hypotheses;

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
        if (const auto* arrow = std::get_if<kernel::Implies>(&fact.node);
            eliminate && arrow && *arrow->conclusion == goal) {
            if (auto premise = prove(*arrow->premise, depth + 1))
                return E::implication_elimination(fact, std::move(proof), std::move(*premise));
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
        for (const bool eliminate : {false, true}) {
            for (std::size_t i = hypotheses.size(); i > 0 && fuel; --i) {
                auto p = E::hypothesis({static_cast<std::uint32_t>(hypotheses.size() - i)});
                if (auto found = use(hypotheses[i - 1], std::move(p), goal, depth + 1, eliminate))
                    return found;
            }
        }
        if (const auto* arrow = std::get_if<kernel::Implies>(&goal.node)) {
            hypotheses.push_back(*arrow->premise);
            auto proof = prove(*arrow->conclusion, depth + 1);
            hypotheses.pop_back();
            if (proof)
                return E::implication_introduction(*arrow->premise, std::move(*proof));
        }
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
        n.text != "==>" && n.text != "->")
        return false;
    if (n.form == Form::Type && n.text != "@Fn" && n.text != "@Type" && n.text != "@Prop" && n.text != "@N" &&
        n.text != "@Z" && n.text != "@Level")
        return false;
    if (n.form == Form::Conditional || n.form == Form::Match || n.form == Form::Member || n.form == Form::Lambda ||
        n.form == Form::Family || (n.form == Form::Apply && n.text.starts_with("@")))
        return false;
    return std::ranges::all_of(n.parts, structural);
}

struct Encode {
    detail::Scope names;
    std::map<std::string, std::size_t> slots;
    std::size_t index(const Node& n) const {
        const auto it = slots.find(n.text);
        check(it != slots.end(), n, "unknown typed Law binder");
        return it->second;
    }

    N type(const Node& n) const {
        if (n.text == "@Fn") {
            N fn{"fn"};
            for (const auto& part : n.parts)
                fn.parts.push_back(type(part));
            return fn;
        }
        if (n.text == "@Type") {
            std::size_t level = 0;
            for (const auto& part : n.parts) {
                std::size_t delta{};
                const auto* end = part.text.data() + part.text.size();
                const auto parsed = std::from_chars(part.text.data(), end, delta);
                check(part.form == Form::Number && parsed.ptr == end && parsed.ec == std::errc{} &&
                          delta <= 255 - level,
                      n, "invalid universe level");
                level += delta;
            }
            return {"sort", level};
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
        return {"rigid", index(n)};
    }

    N bind(const Node& binder) {
        auto t = type(binder[0]);
        detail::bind_name(names, binder, {});
        slots.emplace(binder.text, slots.size());
        return t;
    }

    N expr(const Node& n) {
        if (n.form == Form::Forall || n.form == Form::Exists) {
            const auto prior = *this;
            std::vector<N> types;
            for (const auto& binder : n[0].parts)
                types.push_back(bind(binder));
            auto body = expr(n[1]);
            for (auto it = types.rbegin(); it != types.rend(); ++it)
                body = N{n.form == Form::Forall ? "all" : "some", 0, {*it, std::move(body)}};
            *this = prior;
            return body;
        }
        if (n.form == Form::Name) {
            if (n.text == "true")
                return {"top"};
            if (n.text == "false")
                return {"bottom"};
            return {"ref", index(n)};
        }
        if (n.form == Form::Apply) {
            N call{"call", index(n)};
            for (const auto& arg : n[0].parts)
                call.parts.push_back(expr(arg));
            return call;
        }
        if (n.form == Form::Unary && n.text == "!")
            return {"imp", 0, {expr(n[0]), N{"bottom"}}};
        check(n.form == Form::Binary, n, "unsupported typed expression");
        auto a = expr(n[0]);
        auto b = expr(n[1]);
        if (n.text == "!=")
            return {"imp", 0, {N{"eq", 0, {a, b}}, N{"bottom"}}};
        if (n.text == "==")
            return {"eq", 0, {a, b}};
        if (n.text == "&&")
            return {"and", 0, {a, b}};
        if (n.text == "||")
            return {"or", 0, {a, b}};
        check(n.text == "==>" || n.text == "->", n, "expected logical implication");
        return {"imp", 0, {a, b}};
    }
};
} // namespace

bool TypedLaws::accepts(const Node& law, const frontend::ProofDeclaration* proof) const {
    if (law.form != Form::Schema)
        return false;
    if (proof && proof->statements.size() == 1 && positions.contains(proof->statements.front().reference))
        return true;
    return structural(law) && std::ranges::any_of(law[0].parts, [](const Node& n) {
               return n[0].text == "@Type" || n[0].text == "@Fn" || n[0].text == "@Prop";
           });
}

void TypedLaws::add(const frontend::TokenStream& stream, const Node& law, const frontend::ProofDeclaration* proof,
                    const source::SourceLocation& location, source::ByteSpan& span,
                    std::vector<obligations::Obligation>& obligations) {
    check(structural(law), law, "unsupported expression in typed Law application");
    Encode encoder;
    N context{"context"}, given{"given"}, edge{"direct"};
    for (const auto& binder : law[0].parts) {
        check(binder.text != law.text, binder, "binder shadows Law name");
        context.parts.push_back(encoder.bind(binder));
    }
    for (const auto& premise : law[1].parts) {
        given.parts.push_back(encoder.expr(premise[0]));
        if (!premise.text.empty())
            detail::bind_name(encoder.names, premise, {});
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
                const auto ref = encoder.slots.find(std::string(stream.spelling(arg.span)));
                check(ref != encoder.slots.end(), law, "expected a bound parametric argument");
                edge.parts.push_back({"ref", ref->second});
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
    result.schema = artifact::encode_schema(N{"law", 0, {context, given, goal, edge}});
    check(!result.schema.empty() && result.schema.size() <= available, law, "typed Law reduction limit");
    available -= result.schema.size();
    auto claim = artifact::reduce_schema(result.schema, claims);
    if (!claim)
        reject(law, claim.error());
    result.goal = claim->goal;
    source::Hasher identity;
    identity.update_field(kernel::kKernelVersion);
    identity.update_field(kernel::kFormalCoreVersion);
    identity.update_field(result.schema);
    result.id = {identity.finish()};
    result.evidence = Search{}.prove(result.goal);
    if (!result.evidence) {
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
