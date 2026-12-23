// SPEC: SCHEMA-012, SCHEMA-035, SCHEMA-036, SCHEMA-037, SCHEMA-038, SCHEMA-039, SCHEMA-040, SCHEMA-067, COLLECTION-005.
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_notation.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"
#include "math_typed_quotient.hpp"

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
    std::vector<N> types{};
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
        types.push_back(domain);
        if (domain.tag == "fn")
            functions.insert(formal.text);
        return domain;
    }

    // The role of an earlier claim: a quotient's carrier or a lift's result.
    const N& declared(std::size_t claim, std::size_t part, const Node& n) const {
        const auto& statement = unit.claims.at(claim).statement;
        check(statement.parts.size() == 2 && statement.parts[1].parts.size() > part, n,
              "invalid earlier scalar declaration");
        return statement.parts[1].parts[part];
    }

    // SCHEMA-027. The domain of an encoded value; empty for a proposition.
    N domain(const N& t, const Node& n) const {
        if (t.tag == "ref")
            return types.at(t.slot);
        if (t.tag == "nat_lit" || t.tag == "natSub" || t.tag == "natDiv" || t.tag == "natMod")
            return {"natural"};
        if (t.tag == "int_lit" || t.tag == "toInt" || t.tag == "truncDiv" || t.tag == "truncMod" ||
            t.tag == "euclidDiv" || t.tag == "euclidMod")
            return {"integer"};
        if (t.tag == "decide")
            return {"boolean"};
        if (t.tag == "call")
            return domain(t.parts.front(), n).parts.back();
        if (t.tag == "project")
            return declared(t.slot, 2, n);
        if (t.tag == "choice")
            return domain(t.parts[1], n);
        if (t.tag == "add" || t.tag == "sub" || t.tag == "mul")
            return domain(t.parts.front(), n);
        return {};
    }

    // SCHEMA-027. `@Z(e)` of a natural is the embedding `toInt(e)`,
    // `@Z(e)` of an integer and `@N(e)` of a natural are `e` itself. The
    // partial `@N(e)` of an integer owes `@Z(0) <= e` (SCHEMA-032); the
    // scalar certificate carries no definedness obligation, so it is refused.
    N conversion(const Node& n) {
        auto inner = expr(n[0]);
        const auto from = domain(inner, n).tag;
        check(from == "natural" || from == "integer", n, "'" + n.text + "(e)' converts a value of @N or @Z");
        if (n.text == "@Z")
            return from == "natural" ? N{"toInt", 0, {std::move(inner)}} : inner;
        check(from == "natural", n,
              "'@N(e)' of an integer owes '@Z(0) <= e' (SCHEMA-032), which a quotient declaration or scalar Law "
              "cannot state");
        return inner;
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
            check(n.parts.size() == 1, n, "a conversion takes one argument");
            if (n[0].form != Form::Number)
                return conversion(n);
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
        check(n.form != Form::Number, n,
              "a numeral of a mathematical Law is written with its domain, as '@N(" + n.text + ")' or '@Z(" + n.text +
                  ")' (SCHEMA-027)");
        check(n.form == Form::Binary, n, "expected scalar expression");
        const bool logical = n.text == "&&" || n.text == "||" || n.text == "==>" || n.text == "<==>";
        auto a = expr(n[0], logical);
        auto b = expr(n[1], logical);
        if (n.text == "!=")
            return {"imp", 0, {N{"eq", 0, {a, b}}, N{"bottom"}}};
        if (n.text == "<==>")
            return {"iff", 0, {a, b}};
        if (n.text == ">" || n.text == ">=")
            return {n.text == ">" ? "lt" : "le", 0, {b, a}};
        static const std::map<std::string, std::string> ops{{"==", "eq"},   {"&&", "and"}, {"||", "or"},
                                                            {"==>", "imp"}, {"<", "lt"},   {"<=", "le"},
                                                            {"+", "add"},   {"-", "sub"},  {"*", "mul"}};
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

// A quantifier and a collection literal (COLLECTION-005) make a relation one
// of a typed declaration.
bool scalar_relation(const Node& n) {
    return n.form != Form::Forall && n.form != Form::Exists && !collection_literal(n) &&
           std::ranges::all_of(n.parts, scalar_relation);
}

// COLLECTION-005. The scalar certificate holds no collection.
void refuse_literals(const Node& n) {
    refuse_literal(n);
    for (const auto& part : n.parts)
        refuse_literals(part);
}

// The source domain of an operand over scalar binders, as far as it is
// known before encoding: "@N", "@Z", "bool" or empty.
std::string source_domain(const Node& a, const std::map<std::string, std::string>& binders) {
    if (a.form == Form::Name)
        return binders.contains(a.text) ? binders.at(a.text) : std::string{};
    if (a.form == Form::Apply && (a.text == "@N" || a.text == "@Z"))
        return a.text;
    if (a.form == Form::Apply)
        return a.text == "toInt" || a.text.starts_with("trunc") || a.text.starts_with("euclid") ? "@Z"
               : a.text.starts_with("nat")                                                      ? "@N"
                                                                                                : "";
    if (a.form == Form::Unary && a.text == "-")
        return "@Z";
    if (a.form == Form::Binary && (a.text == "+" || a.text == "-" || a.text == "*"))
        return source_domain(a[0], binders);
    if (a.form == Form::Conditional)
        return source_domain(a[1], binders);
    return {};
}
} // namespace

bool TypedLaws::scalar_declaration(const Node& n, const frontend::ProofDeclaration* proof) const {
    // SCHEMA-012, SCHEMA-086. The scalar certificate states a quotient over
    // one unrestricted scalar with a quantifier-free relation and its lifts;
    // every other quotient and every lift over one is a typed declaration.
    if (n.form == Form::Quotient) {
        const auto scalar = [](const Node& b) {
            return b[0].text == "@N" || b[0].text == "@Z" || b[0].text == "bool";
        };
        return n[0].parts.size() != 2 || (std::ranges::all_of(n[0].parts, scalar) && scalar_relation(n[1]));
    }
    if (n.form == Form::Lift)
        return std::ranges::none_of(n[0].parts, [&](const Node& b) { return typed_quotient(*this, b[0].text); });
    if (n.form != Form::Schema)
        return false;
    // SCHEMA-031, SCHEMA-098. One application of a scalar Law is a scalar
    // certificate where that states the Law. Elsewhere a typed claim cites it.
    const auto beyond = [](const auto& self, const Node& a) -> bool {
        return a.form == Form::Forall || a.form == Form::Exists || a.form == Form::Match ||
               std::ranges::any_of(a.parts, [&](const Node& part) { return self(self, part); });
    };
    const auto bound = [&](const Node& b) {
        const auto& type = b[0].text;
        return type == "@N" || type == "@Z" || type == "bool" || type == "@Fn" || quotients.contains(type);
    };
    if (proof && proof->statements.size() == 1 && scalar_laws.contains(proof->statements.front().reference) &&
        std::ranges::all_of(n[0].parts, bound) && !beyond(beyond, n[1]) && !beyond(beyond, n[2]))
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
        // SCHEMA-027. `@Z(e)` of a natural takes the path of `toInt(e)`; the partial
        // `@N(e)` of an integer takes the typed path, which owes its bound.
        if (a.form == Form::Apply && (a.text == "@N" || a.text == "@Z") && a.parts.size() == 1 &&
            a[0].form != Form::Number) {
            const auto from = source_domain(a[0], binders);
            if (a.text == "@N" && from != "@N")
                return false;
            model |= a.text == "@Z" && from == "@N";
        }
        if (a.form == Form::Apply && a.text != "@N" && a.text != "@Z") {
            if (!(detail::model_operation(a.text) && a.text != "contains") && a.text != "holds" && a.text != "decide" &&
                a.text != "toInt")
                return false;
            model = true;
        }
        // COLLECTION-005. A collection literal makes its Law a typed Law.
        return a.form != Form::Forall && a.form != Form::Exists && a.form != Form::Match && !collection_literal(a) &&
               std::ranges::all_of(a.parts, [&](const auto& child) { return self(self, child); });
    };
    return supported(supported, n) && model;
}

void TypedLaws::add_scalar(std::size_t index, const frontend::TokenStream& stream, const Node& n,
                           const frontend::ProofDeclaration* proof, const source::SourceLocation& location,
                           source::ByteSpan& span, std::vector<obligations::Obligation>& obligations) {
    refuse_literals(n);
    Scalar encoder{*this, obligations};
    const auto publish = [&](const std::string& name, N role) {
        if (n.form != Form::Schema)
            claimed.insert(name);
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
        encoder.types.back() = encoder.declared(domain.slot, 1, n);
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
            for (const auto& arg : step.arguments) {
                const auto actual = parse_argument(stream.spelling(arg.span));
                refuse_literals(actual);
                edge.parts.push_back(encoder.expr(actual));
            }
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
