// SPEC: SCHEMA-012, SCHEMA-035, SCHEMA-036, SCHEMA-037, SCHEMA-038, SCHEMA-039, SCHEMA-040, SCHEMA-067.
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;

struct Scalar {
    TypedLaws& unit;
    const std::vector<obligations::Obligation>& previous;
    bool local_dependency{};
    bool concrete_boolean{};
    detail::Scope names{};
    std::map<std::string, std::size_t> slots{};
    std::set<std::string> functions{};

    N digest(std::size_t index) {
        local_dependency |= previous.at(index).local_schema;
        return {"d" + unit.claims.at(index).identity};
    }

    // SCHEMA-031. Besides scalars and earlier quotients a quotient Law
    // binds functions over unrestricted scalars, observed by their calls.
    N type(const Node& n, bool function = true) {
        if (n.text == "@N")
            return {"natural"};
        if (n.text == "@Z")
            return {"integer"};
        if (n.text == "bool")
            return {"boolean"};
        if (n.form == Form::Type && n.text == "@Fn") {
            check(function && n.parts.size() >= 2 && n.parts.size() <= 17, n,
                  "a function parameter of a quotient Law maps bool, @N or @Z to one of them (SCHEMA-031)");
            N signature{"fn"};
            for (const auto& part : n.parts) {
                auto t = type(part, false);
                check(t.tag != "quot", part,
                      "a function parameter of a quotient Law maps bool, @N or @Z to one of them (SCHEMA-031)");
                signature.parts.push_back(std::move(t));
            }
            return signature;
        }
        check(n.form == Form::Name && unit.quotients.contains(n.text), n,
              function ? "a quotient Law binds bool, @N, @Z, earlier quotients and functions over bool, @N and @Z"
                       : "a function parameter of a quotient Law maps bool, @N or @Z to one of them (SCHEMA-031)");
        const auto [position, first] = unit.quotients.at(n.text);
        unit.used_definitions.insert(position);
        return {"quot", first, {digest(first), digest(first + 1), digest(first + 2)}};
    }

    N binder(const Node& formal) {
        auto domain = type(formal[0]);
        detail::bind_name(names, formal, {});
        slots.emplace(formal.text, slots.size());
        if (domain.tag == "fn")
            functions.insert(formal.text);
        return domain;
    }

    // SCHEMA-035. Make each conversion in a concrete Boolean Law explicit
    // in the certificate. Replay still checks the operand and decidability.
    N expr(const Node& n, bool proposition = false) {
        auto term = raw(n);
        if (concrete_boolean) {
            const auto& tag = term.tag;
            if (proposition && (tag == "ref" || tag == "decide" || tag == "choice"))
                return {"holds", 0, {std::move(term)}};
            if (!proposition && (tag == "top" || tag == "bottom" || tag == "holds" || tag == "imp" || tag == "iff" ||
                                 tag == "and" || tag == "or" || tag == "eq" || tag == "lt" || tag == "le"))
                return {"decide", 0, {std::move(term)}};
        }
        return term;
    }

    N raw(const Node& n) {
        if (n.form == Form::Name) {
            if (n.text == "true" || n.text == "false")
                return {n.text == "true" ? "top" : "bottom"};
            check(slots.contains(n.text), n, "unknown scalar variable");
            return {"ref", slots.at(n.text)};
        }
        if (n.form == Form::Apply && (n.text == "@N" || n.text == "@Z")) {
            std::size_t value{};
            const auto* end = n[0].text.data() + n[0].text.size();
            const auto parsed = std::from_chars(n[0].text.data(), end, value);
            check(n[0].form == Form::Number && parsed.ptr == end && parsed.ec == std::errc{}, n,
                  "invalid scalar literal");
            return {n.text == "@N" ? "nat_lit" : "int_lit", value};
        }
        if (n.form == Form::Conditional)
            return {"choice", 0, {expr(n[0], true), expr(n[1]), expr(n[2])}};
        if (n.form == Form::Apply && detail::model_operation(n.text) && n.text != "contains") {
            check(n[0].parts.size() == 2, n, "binary model operation arity");
            return {n.text, 0, {expr(n[0][0]), expr(n[0][1])}};
        }
        if (n.form == Form::Apply && functions.contains(n.text)) {
            check(n.text != "holds" && n.text != "decide" && n.text != "toInt" && !unit.lifts.contains(n.text), n,
                  "ambiguous call");
            N call{"call", 0, {N{"ref", slots.at(n.text)}}};
            for (const auto& argument : n[0].parts)
                call.parts.push_back(expr(argument));
            return call;
        }
        if (n.form == Form::Apply && n[0].parts.size() == 1) {
            if (n.text == "holds" || n.text == "decide" || n.text == "toInt") {
                check(!names.contains(n.text), n, "ambiguous intrinsic");
                return {n.text, 0, {expr(n[0][0], n.text == "decide")}};
            }
            check(unit.lifts.contains(n.text), n, "unknown quotient lift");
            const auto [position, at] = unit.lifts.at(n.text);
            unit.used_definitions.insert(position);
            return {"project", at, {digest(at), expr(n[0][0])}};
        }
        if (n.form == Form::Unary && n.text == "!")
            return {"imp", 0, {expr(n[0], true), N{"bottom"}}};
        if (n.form == Form::Unary && n.text == "-")
            return {"sub", 0, {N{"int_lit"}, expr(n[0])}};
        check(n.form == Form::Binary, n, "expected scalar expression");
        const bool logical = n.text == "&&" || n.text == "||" || n.text == "==>" || n.text == "->" || n.text == "<==>";
        auto a = expr(n[0], logical);
        auto b = expr(n[1], logical);
        if (n.text == "!=")
            return {"imp", 0, {N{"eq", 0, {a, b}}, N{"bottom"}}};
        if (n.text == "<==>")
            return {"iff", 0, {a, b}};
        if (n.text == ">" || n.text == ">=")
            return {n.text == ">" ? "lt" : "le", 0, {b, a}};
        static const std::map<std::string, std::string> ops{{"==", "eq"},  {"&&", "and"}, {"||", "or"}, {"==>", "imp"},
                                                            {"->", "imp"}, {"<", "lt"},   {"<=", "le"}, {"+", "add"},
                                                            {"-", "sub"},  {"*", "mul"}};
        check(ops.contains(n.text), n, "unsupported scalar operation");
        return {ops.at(n.text), 0, {std::move(a), std::move(b)}};
    }
};

bool local(const frontend::Syntax& syntax, std::size_t offset) {
    for (const auto& scope : syntax.namespaces)
        if (scope.body.offset <= offset && offset < scope.body.end() &&
            std::ranges::any_of(scope.path, [](const auto& step) { return step.name.empty(); }))
            return true;
    return false;
}
} // namespace

bool TypedLaws::scalar_declaration(const Node& n, const frontend::ProofDeclaration* proof) const {
    if (n.form == Form::Quotient || n.form == Form::Lift)
        return true;
    if (n.form != Form::Schema)
        return false;
    if (proof && proof->statements.size() == 1 && scalar_laws.contains(proof->statements.front().reference))
        return true;
    if (std::ranges::any_of(n[0].parts, [&](const auto& binder) { return quotients.contains(binder[0].text); }))
        return true;
    if (proof || std::ranges::any_of(n[0].parts, [](const auto& b) {
            return b[0].text != "@N" && b[0].text != "@Z" && b[0].text != "bool";
        }))
        return false;
    bool model =
        std::ranges::all_of(n[0].parts, [](const auto& b) { return b[0].text == "bool"; }) &&
        (n[1].parts.size() > 1 || std::ranges::any_of(n[1].parts, [](const auto& p) { return !p.text.empty(); }));
    std::map<std::string, std::string> binders;
    for (const auto& b : n[0].parts)
        binders.emplace(b.text, b[0].text);
    const auto supported = [&](const auto& self, const Node& a) -> bool {
        if (a.form == Form::Apply && a.text != "@N" && a.text != "@Z") {
            if (!(detail::model_operation(a.text) && a.text != "contains") && a.text != "holds" && a.text != "decide" &&
                a.text != "toInt")
                return false;
            model = true;
        }
        return a.form != Form::Forall && a.form != Form::Exists && a.form != Form::Match &&
               std::ranges::all_of(a.parts, [&](const auto& child) { return self(self, child); });
    };
    return supported(supported, n) && model;
}

void TypedLaws::add_scalar(std::size_t index, const frontend::TokenStream& stream, const Node& n,
                           const frontend::ProofDeclaration* proof, const source::SourceLocation& location,
                           source::ByteSpan& span, std::vector<obligations::Obligation>& obligations) {
    Scalar encoder{*this, obligations};
    const auto publish = [&](const std::string& name, N role) {
        obligations::Obligation law;
        law.subject = name;
        law.range = {location, span};
        law.schema = artifact::encode_schema({"scalar", 0, {N{"name_" + name}, std::move(role)}});
        check(!law.schema.empty() && law.schema.size() <= available, n, "scalar Law reduction limit");
        available -= law.schema.size();
        auto claim = artifact::reduce_schema(law.schema, claims);
        if (!claim)
            detail::reject(n, claim.error());
        law.goal = claim->goal;
        source::Hasher identity;
        identity.update_field(kernel::kKernelVersion);
        identity.update_field(kernel::kFormalCoreVersion);
        identity.update_field(law.schema);
        law.id = {identity.finish()};
        law.local_schema = encoder.local_dependency || local(source_syntax, span.offset);
        const auto candidate = candidates.find(claim->identity);
        if (n.form == Form::Schema && !law.local_schema && candidate != candidates.end()) {
            const auto& imported = *candidate->second;
            auto doc = artifact::read_evidence(imported.record.evidence);
            if (!doc || doc->kernel != kernel::kKernelVersion || doc->core != kernel::kFormalCoreVersion ||
                !doc->definitions.empty() || doc->obligations.size() != 1)
                throw ProofFailure("invalid scalar Law interface evidence");
            auto& e = doc->obligations.front();
            if (e.schema != law.schema || e.id != artifact::schema_id(law.schema, claim->identity) ||
                e.origin != "law proposition" || e.subject != name || imported.record.name != name ||
                e.goal != law.goal || !e.proof || !e.premises.empty())
                throw ProofFailure("scalar Law interface mismatch");
            law.schema_origin = imported.origin;
            law.evidence = std::move(e.proof);
        }
        claims.push_back(std::move(*claim));
        obligations.push_back(std::move(law));
    };
    if (n.form == Form::Quotient) {
        check(n[0].parts.size() == 2, n, "quotient arity");
        const auto left = encoder.binder(n[0][0]);
        const auto right = encoder.binder(n[0][1]);
        check(left == right && left.tag != "fn" && left.tag != "quot", n, "quotient requires one scalar carrier");
        const std::vector<N> relation{N{"name_" + n.text}, left, encoder.expr(n[1])};
        check(quotients.emplace(n.text, std::pair{index, claims.size()}).second, n, "duplicate quotient");
        publish(n.text + "Reflexive", N{"reflexive", 0, relation});
        publish(n.text + "Symmetric", N{"symmetric", 0, relation});
        publish(n.text + "Transitive", N{"transitive", 0, relation});
        return;
    }
    if (n.form == Form::Lift) {
        check(n[0].parts.size() == 1, n, "lift arity");
        auto domain = encoder.binder(n[0][0]);
        check(domain.tag == "quot", n, "expected earlier quotient");
        auto result = encoder.type(n[1]);
        check(result.tag != "fn", n[1], "lift requires a scalar result");
        auto body = encoder.expr(n[2]);
        check(lifts.emplace(n.text, std::pair{index, claims.size()}).second, n, "duplicate quotient lift");
        publish(n.text + "Independent", N{"independent", 0, {N{"name_" + n.text}, domain, result, body}});
        return;
    }
    N context{"context"}, given{"given"}, edge{"direct"};
    for (const auto& formal : n[0].parts)
        context.parts.push_back(encoder.binder(formal));
    encoder.concrete_boolean = std::ranges::all_of(context.parts, [](const N& t) { return t.tag == "boolean"; });
    for (const auto& condition : n[1].parts) {
        given.parts.push_back(encoder.expr(condition[0], true));
        if (!condition.text.empty())
            detail::bind_name(encoder.names, condition, {});
    }
    auto goal = encoder.expr(n[2], true);
    if (proof) {
        check(proof->statements.size() == 1, n, "expected one scalar Law application");
        const auto& step = proof->statements.front();
        check(step.kind == frontend::ProofStatementKind::Exact && step.evidence_scope.empty() &&
                  scalar_laws.contains(step.reference),
              n, "expected an earlier scalar Law");
        const auto at = scalar_laws.at(step.reference);
        edge = N{"specialize", at, {encoder.digest(at)}};
        if (step.arguments.empty()) {
            for (std::size_t i = 0; i < context.parts.size(); ++i)
                edge.parts.push_back({"ref", i});
        } else
            for (const auto& arg : step.arguments)
                edge.parts.push_back(encoder.expr(parse_argument(stream.spelling(arg.span))));
        check(proof->body.offset == span.end() && proof->body.end() <= stream.text().size(), n,
              "scalar proof span mismatch");
        span.length += proof->body.length;
        check(!stream.spelling(span).contains('#'), n, "directive inside a scalar proof");
    }
    const auto remainder = [](const auto& self, const N& t) -> bool {
        return t.tag == "euclidMod" || std::ranges::any_of(t.parts, [&](const N& child) { return self(self, child); });
    };
    if (!proof && goal.tag == "eq" && remainder(remainder, goal)) {
        const N candidate{"theorem", 0, {context, given, goal, N{"residue"}}};
        const auto schema = artifact::encode_schema({"scalar", 0, {N{"name_" + n.text}, candidate}});
        if (!schema.empty() && schema.size() <= available && artifact::reduce_schema(schema, claims))
            edge = N{"residue"};
    }
    check(scalar_laws.emplace(n.text, claims.size()).second, n, "duplicate scalar Law");
    publish(n.text, N{"theorem", 0, {std::move(context), std::move(given), std::move(goal), std::move(edge)}});
}
} // namespace cppl::driver::math
