// SPEC: SCHEMA-086, SCHEMA-087 (RFC 0064). A quotient of a typed unit is
// stated in the certificate with its carrier and relation; the reader reads
// it as its carrier. The equivalence and independence Laws the reader asks
// for are ordinary typed Laws of the declaration, proven here.
#include "math_typed_quotient.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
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

// An ordinary typed Law of the declaration, proven like any other: a claim
// that is not proven fails the unit and is never assumed.
void offer(TypedLaws& laws, const std::string& subject, std::vector<const Node*> binders,
           const std::vector<const Node*>& premises, const Node& goal, const source::SourceRange& range,
           std::vector<obligations::Obligation>& obligations) {
    const Node law{Form::Schema, subject, goal.line};
    Sequent sequent;
    sequent.binders = std::move(binders);
    sequent.parameters = sequent.binders.size();
    for (const auto* premise : premises)
        sequent.premises.push_back({"", premise});
    sequent.goal = &goal;
    (void)laws.emit(law, sequent, nullptr, false, range, obligations);
}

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
    const source::SourceRange range{location, span};
    const auto line = n.line;
    if (n.form == Form::Quotient) {
        // QR2. Reflexive, symmetric and transitive, exactly as the reader
        // rebuilds them from the declaration.
        const auto& x = params[0];
        const auto& y = params[1];
        auto z = y;
        z.text = fresh(n, y.text);
        const auto& r = n[1];
        const auto xx = renamed(r, {{y.text, x.text}});
        const auto yx = renamed(r, {{x.text, y.text}, {y.text, x.text}});
        const auto yz = renamed(r, {{x.text, y.text}, {y.text, z.text}});
        const auto xz = renamed(r, {{y.text, z.text}});
        offer(laws, n.text + "Reflexive", {&x}, {}, xx, range, obligations);
        offer(laws, n.text + "Symmetric", {&x, &y}, {&r}, yx, range, obligations);
        offer(laws, n.text + "Transitive", {&x, &y, &z}, {&r, &yz}, xz, range, obligations);
        return;
    }
    // QR4. A definition over quotients respects the relation of each
    // quotient parameter, changed one at a time.
    const bool proposition = n[1].form == Form::Type && n[1].text == "@Prop";
    std::size_t ordinal = 0;
    for (std::size_t j = 0; j < params.size(); ++j) {
        if (!quotient_type_name(laws, params[j][0]))
            continue;
        auto other = params[j];
        other.text = fresh(n, params[j].text);
        std::vector<const Node*> binders;
        Node left{Form::Apply, n.text, line}, right{Form::Apply, n.text, line};
        Node left_args{Form::List, "", line}, right_args{Form::List, "", line};
        for (const auto& param : params) {
            binders.push_back(&param);
            left_args.add(name(param.text, line));
            right_args.add(name(&param == &params[j] ? other.text : param.text, line));
        }
        binders.push_back(&other);
        left.add(std::move(left_args));
        right.add(std::move(right_args));
        const auto premise = binary("==", name(params[j].text, line), name(other.text, line), line);
        const auto goal = binary(proposition ? "<==>" : "==", std::move(left), std::move(right), line);
        ++ordinal;
        offer(laws, n.text + "Independent" + (ordinal > 1 ? std::to_string(ordinal) : std::string{}), binders,
              {&premise}, goal, range, obligations);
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
