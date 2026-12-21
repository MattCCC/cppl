// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030
#include "math_encode.hpp"

#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <charconv>
#include <cstddef>
#include <map>
#include <ranges>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;
} // namespace

std::size_t Encode::index(const Node& n) const {
    const auto it = slots.find(n.text);
    check(it != slots.end(), n, "unknown typed Law binder");
    return it->second;
}

std::size_t Encode::number(const Node& n) {
    std::size_t value{};
    const auto* end = n.text.data() + n.text.size();
    const auto parsed = std::from_chars(n.text.data(), end, value);
    check(n.form == Form::Number && parsed.ptr == end && parsed.ec == std::errc{}, n, "invalid typed numeral");
    return value;
}

std::size_t Encode::numeral(const Node& n) {
    const auto value = number(n);
    check(value <= 255, n, "invalid universe level");
    return value;
}

N Encode::argument(const Node& n, const std::string& kind) {
    if (kind == "@Type")
        return type(n);
    if (kind == "@Level" && n.form == Form::Number)
        return {"numeral", numeral(n)};
    return expr(n);
}

Encode Encode::closed_scope() const {
    Encode scope;
    scope.helpers = helpers;
    scope.structures = structures;
    return scope;
}

N Encode::telescope(const Node& params) {
    check(!params.parts.empty() && params.parts.size() <= 64, params, "expected a nonempty parameter telescope");
    N signature{"telescope"};
    for (const auto& formal : params.parts)
        signature.parts.push_back(bind(formal));
    return signature;
}

N Encode::type(const Node& n) {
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

N Encode::bind(const Node& binder) {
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

N Encode::definition(const Node& n) {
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
        N entry{
            "definition", 0, {N{"name_" + n.text}, std::move(context), local.type((*decl)[1]), local.expr((*decl)[2])}};
        --helpers->depth;
        helpers->unit.used_definitions.insert(position);
        helpers->slots.emplace(n.text, helpers->declarations.parts.size());
        helpers->declarations.parts.push_back(std::move(entry));
    }
    N use{"use", helpers->slots.at(n.text)};
    for (const auto& argument : n[0].parts) {
        if (argument.form == Form::Type || argument.text == "bool" || helpers->unit.inductives.contains(argument.text))
            use.parts.push_back(type(argument));
        else if (argument.form == Form::Number)
            use.parts.push_back({"numeral", numeral(argument)});
        else
            use.parts.push_back(expr(argument));
    }
    return use;
}

N Encode::expr(const Node& n) {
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
         detail::model_operation(n.text) || n.text == "heq" || n.text == "fst" || n.text == "snd" || n.text == "up" ||
         n.text == "down" || n.text == "holds" || n.text == "decide" || n.text == "toInt")) {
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
} // namespace cppl::driver::math
