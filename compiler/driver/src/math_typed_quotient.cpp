// SPEC: SCHEMA-086, SCHEMA-087, SCHEMA-096 (RFC 0064). A quotient of a typed
// unit is stated in the certificate with its carrier and relation; the reader
// reads it as its carrier. The equivalence and independence Laws the reader
// asks for are ordinary typed Laws of the declaration: an earlier Law with
// the same statement proves such a claim, else the automation does.
#include "math_typed_quotient.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;

bool same(const Node& a, const Node& b) {
    return a.form == b.form && a.text == b.text && a.parts.size() == b.parts.size() &&
           std::ranges::equal(a.parts, b.parts, same);
}

bool spelled(const Node& n, const std::string& name) {
    return n.text == name || std::ranges::any_of(n.parts, [&](const Node& child) { return spelled(child, name); });
}

// A name no node of the declaration spells, for one more carrier value.
std::string fresh(const Node& declaration, std::string name) {
    do
        name += "__";
    while (spelled(declaration, name));
    return name;
}

// The relation's values renamed at once. A bound name inside the relation
// never equals a parameter name, and the fresh one occurs nowhere.
Node renamed(const Node& n, const std::map<std::string, std::string>& to) {
    Node out = n;
    const bool named = n.form == Form::Name || n.form == Form::Apply || (n.form == Form::Member && !n.text.empty());
    if (named && to.contains(n.text))
        out.text = to.at(n.text);
    for (auto& child : out.parts)
        child = renamed(child, to);
    return out;
}

Node name(const std::string& text, std::size_t line) {
    return {Form::Name, text, line};
}

Node binary(const std::string& op, Node a, Node b, std::size_t line) {
    Node out{Form::Binary, op, line};
    out.add(std::move(a));
    out.add(std::move(b));
    return out;
}

bool quotient_type_name(const TypedLaws& laws, const Node& type) {
    return type.form == Form::Name && typed_quotient(laws, type.text);
}

bool mentions(const TypedLaws& laws, const Node& n) {
    if ((n.form == Form::Name || n.form == Form::Apply) && laws.definitions.contains(n.text)) {
        const auto* declaration = laws.definitions.at(n.text).second;
        if (declaration->form == Form::Quotient || declaration->form == Form::Lift ||
            std::ranges::any_of(declaration->parts, [&](const Node& part) { return mentions(laws, part); }))
            return true;
    }
    return std::ranges::any_of(n.parts, [&](const Node& child) { return mentions(laws, child); });
}

// A claim of a declaration as the Law of the unit that it is.
Node claim(std::string name, std::vector<Node> binders, std::vector<Node> premises, Node goal) {
    const auto line = goal.line;
    Node law{Form::Schema, std::move(name), line};
    Node parameters{Form::List, "", line}, conditions{Form::List, "", line};
    for (auto& binder : binders)
        parameters.add(std::move(binder));
    for (auto& premise : premises) {
        Node condition{Form::Binder, "", line};
        condition.add(std::move(premise));
        conditions.add(std::move(condition));
    }
    law.add(std::move(parameters));
    law.add(std::move(conditions));
    law.add(std::move(goal));
    return law;
}

// The declaration whose claims are stated, and where they stand.
struct Declaration {
    TypedLaws& laws;
    const frontend::TokenStream& stream;
    const Node& node;
    source::SourceLocation& location;
    source::SourceRange range;
    std::vector<obligations::Obligation>& obligations;

    // SCHEMA-096. The first earlier typed Law whose parameters, premises and
    // conclusion are those of the statement, in the form in which the reader
    // compares them at a lemma step.
    [[nodiscard]] const std::pair<const std::string, std::size_t>* earlier(const N& statement) const {
        const std::pair<const std::string, std::size_t>* found = nullptr;
        for (const auto& entry : laws.positions) {
            const auto& prior = laws.claims.at(entry.second).statement;
            if ((!found || entry.second < found->second) && prior.parts.at(0) == statement.parts.at(0) &&
                prior.parts.at(1) == statement.parts.at(1) && prior.parts.at(2) == statement.parts.at(2))
                found = &entry;
        }
        return found;
    }

    // A claim is proven by the earlier Law that has its statement, else like
    // any Law without a body. One that is not proven fails the unit and is
    // never assumed. `meaning` says what it states.
    void state(Node law, const std::string& meaning) {
        const Node& stated = laws.stated.emplace_back(std::move(law));
        laws.claimed.emplace(stated.text, laws.horizon);
        check(!laws.positions.contains(stated.text), stated,
              "an earlier Law has the name of a claim that '" + node.text + "' states (SCHEMA-040)");
        const auto sequent = declared_sequent(stated);
        proof::Body body{laws, stream, stated, location, obligations};
        const auto statement = body.read(sequent, {}).statement;
        std::size_t position = 0;
        std::string means;
        if (const auto* prior = earlier(statement)) {
            means = "the earlier Law '" + prior->first + "' proves it (SCHEMA-096)";
            position = laws.conclude(stated, sequent, {body.lemma(prior->second)}, range, obligations);
        } else {
            means = "a Law before '" + node.text +
                    "' with exactly these parameters, premises and conclusion would prove it, and may have a written "
                    "proof (SCHEMA-096)";
            try {
                position = laws.automatic(stream, stated, sequent, location, range, obligations);
            } catch (const ProofFailure& failure) {
                throw ProofFailure(std::string(failure.what()) + " for '" + stated.text + "': " + meaning + "; " +
                                   means);
            }
        }
        obligations.at(position).explanation = {meaning, means};
        laws.publish(stated, position);
    }
};

void refuse_values(const TypedLaws& laws, const Node& n) {
    check(n.form != Form::Apply || !typed_quotient(laws, n.text), n,
          "a quotient is a type; a value of it is a parameter or the result of a definition or lift (SCHEMA-086)");
    for (const auto& child : n.parts)
        refuse_values(laws, child);
}
} // namespace

bool typed_quotient(const TypedLaws& laws, std::string_view name) {
    const auto found = laws.definitions.find(std::string(name));
    return found != laws.definitions.end() && found->second.second->form == Form::Quotient;
}

void refuse_quotient_type(const TypedLaws& laws, const Node& type) {
    check(!typed_quotient(laws, type.text), type,
          "a 'let' is of no quotient type, and '" + type.text +
              "' is a quotient: a quotient type is admitted only as the type of a Law or lift parameter, of a variable "
              "quantified in a Law's statement and of a definition result (SCHEMA-086); declare the term of the "
              "carrier type");
    for (const auto& part : type.parts)
        refuse_quotient_type(laws, part);
}

bool typed_quotient_unit(const TypedLaws& laws, const Node& n) {
    if (n.form == Form::Quotient || n.form == Form::Lift)
        return true;
    return (n.form == Form::Definition || n.form == Form::Schema) && mentions(laws, n);
}

void add_typed_quotient_unit(TypedLaws& laws, std::size_t index, const frontend::TokenStream& stream, const Node& n,
                             const frontend::ProofDeclaration* proof, source::SourceLocation& location,
                             source::ByteSpan& span, std::vector<obligations::Obligation>& obligations) {
    refuse_values(laws, n);
    if (n.form == Form::Schema) {
        laws.add(stream, n, proof, location, span, obligations);
        return;
    }
    check(structural(n), n, "unsupported expression in a mathematical declaration");
    const auto& params = n[0].parts;
    if (n.form == Form::Quotient)
        check(params.size() == 2 && same(params[0][0], params[1][0]), n,
              "a quotient declares two values of one carrier (SCHEMA-086)");
    else
        for (const auto& param : params)
            check(!laws.quotients.contains(param[0].text), param,
                  "'" + param[0].text +
                      "' is a scalar quotient (SCHEMA-012): a lift over it takes it as its only parameter and returns "
                      "bool, @N or @Z");
    laws.remember_definition(index, n);
    laws.used_definitions.insert(index);
    Declaration declaration{laws, stream, n, location, {location, span}, obligations};
    const auto line = n.line;
    if (n.form == Form::Quotient) {
        // QR2. Reflexive, symmetric and transitive, exactly as the reader
        // rebuilds them from the declaration.
        const auto& x = params[0];
        const auto& y = params[1];
        auto z = y;
        z.text = fresh(n, y.text);
        const auto& r = n[1];
        const auto yx = renamed(r, {{x.text, y.text}, {y.text, x.text}});
        const auto yz = renamed(r, {{x.text, y.text}, {y.text, z.text}});
        const auto xz = renamed(r, {{y.text, z.text}});
        const auto relation = "the claim is that the relation R of '" + n.text + "' is ";
        declaration.state(claim(n.text + "Reflexive", {x}, {}, renamed(r, {{y.text, x.text}})),
                          relation + "reflexive: for a carrier value x, R(x, x)");
        declaration.state(claim(n.text + "Symmetric", {x, y}, {r}, yx),
                          relation + "symmetric: for carrier values x and y, R(x, y) gives R(y, x)");
        declaration.state(claim(n.text + "Transitive", {x, y, z}, {r, yz}, xz),
                          relation +
                              "transitive: for carrier values x, y and z, R(x, y) and then R(y, z) give R(x, z)");
        return;
    }
    // QR4. A definition over quotients respects the relation of each
    // quotient parameter, changed one at a time.
    const bool proposition = n[1].form == Form::Type && n[1].text == "@Prop";
    const std::string alike = proposition ? "equivalent" : quotient_type_name(laws, n[1]) ? "related" : "equal";
    std::size_t ordinal = 0;
    for (std::size_t j = 0; j < params.size(); ++j) {
        if (!quotient_type_name(laws, params[j][0]))
            continue;
        auto other = params[j];
        other.text = fresh(n, params[j].text);
        std::vector<Node> binders = params;
        Node left{Form::Apply, n.text, line}, right{Form::Apply, n.text, line};
        Node left_args{Form::List, "", line}, right_args{Form::List, "", line};
        for (const auto& param : params) {
            left_args.add(name(param.text, line));
            right_args.add(name(&param == &params[j] ? other.text : param.text, line));
        }
        left.add(std::move(left_args));
        right.add(std::move(right_args));
        auto premise = binary("==", name(params[j].text, line), name(other.text, line), line);
        binders.push_back(std::move(other));
        declaration.state(claim(detail::independence_name(n.text, ++ordinal), std::move(binders), {std::move(premise)},
                                binary(proposition ? "<==>" : "==", std::move(left), std::move(right), line)),
                          "the claim is that '" + n.text + "' respects the relation of its parameter '" +
                              params[j].text + "': over the carriers, for the parameters of '" + n.text +
                              "' and then one more value x of the type of '" + params[j].text + "', if '" +
                              params[j].text + "' and x are related, the results are " + alike);
    }
}

N quotient_type(Encode& encoder, const Node& name) {
    auto& helpers = *encoder.helpers;
    const auto& [position, declaration] = helpers.unit.definitions.at(name.text);
    if (!helpers.slots.contains(name.text)) {
        check(helpers.depth < 32 && helpers.slots.size() < 64, name, "definition depth or size limit");
        ++helpers.depth;
        auto scope = encoder.closed_scope();
        const auto& params = (*declaration)[0];
        auto carrier = scope.type(params[0][0]);
        (void)scope.bind(params[0]);
        (void)scope.bind(params[1]);
        auto relation = scope.expr((*declaration)[1]);
        --helpers.depth;
        helpers.unit.used_definitions.insert(position);
        helpers.slots.emplace(name.text, helpers.declarations.parts.size());
        helpers.declarations.parts.push_back(
            {"quotient", 0, {N{"name_" + name.text}, N{"context"}, std::move(carrier), std::move(relation)}});
    }
    return {"quot", helpers.slots.at(name.text)};
}
} // namespace cppl::driver::math
