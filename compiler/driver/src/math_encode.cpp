// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030, SCHEMA-076
#include "math_encode.hpp"

#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"
#include "math_typed_quotient.hpp"

#include <charconv>
#include <cstddef>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;

Node call(std::string name, std::vector<Node> arguments, const Node& at) {
    Node list{Form::List, "", at.line};
    list.offset = at.offset;
    for (auto& argument : arguments)
        list.add(std::move(argument));
    Node result{Form::Apply, std::move(name), at.line};
    result.offset = at.offset;
    result.add(std::move(list));
    return result;
}
} // namespace

N negated(const N& p) {
    if (p.tag == "imp" && !p.slot && p.parts.size() == 2 && p.parts[1] == N{"bottom"})
        return p.parts[0];
    return {"imp", 0, {p, N{"bottom"}}};
}

N boolean_term(N value, const N& type) {
    if (type.tag != "boolean")
        return value;
    if (value == N{"top"} || value == N{"bottom"})
        return {"decide", 0, {std::move(value)}};
    if ((value.tag == "choice" || value.tag == "branch") && !value.slot && value.parts.size() == 3)
        for (std::size_t arm = 1; arm < 3; ++arm)
            value.parts[arm] = boolean_term(std::move(value.parts[arm]), type);
    return value;
}

Node collection_notation(const Node& n) {
    if (n.form == Form::Index) {
        check(n.parts.size() >= 2, n, "expected an index");
        Node result = n[0];
        for (std::size_t i = 1; i < n.parts.size(); ++i)
            result = call("at", {std::move(result), n[i]}, n);
        return result;
    }
    check(n.form == Form::Member, n, "expected member notation");
    const bool named = !n.text.empty();
    Node receiver = named ? Node{Form::Name, n.text, n.line} : n[0];
    if (named)
        receiver.offset = n.offset;
    const auto& member = n[named ? 0 : 1];
    const std::size_t listed = named ? 1 : 2;
    const auto& name = member.text;
    check(name == "size" || name == "contains" || name == "at", member,
          "unknown member '" + name +
              "' of a mathematical collection; a collection has size(), contains(x), at(i) and [i] (SCHEMA-076)");
    check(n.parts.size() > listed, member,
          "the collection member '" + name + "' is a function; write '." + name + (name == "size" ? "()'" : "(x)'"));
    const auto& arguments = n[listed].parts;
    const std::size_t arity = name == "size" ? 0 : 1;
    check(arguments.size() == arity, member,
          "the collection member '" + name + (arity ? "' takes one argument" : "' takes no argument"));
    std::vector<Node> actuals{std::move(receiver)};
    actuals.insert(actuals.end(), arguments.begin(), arguments.end());
    return call(name, std::move(actuals), n);
}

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
    if (n.form == Form::Name && helpers && typed_quotient(helpers->unit, n.text))
        return quotient_type(*this, n);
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
    if (const auto [slot, fresh] = slots.emplace(binder.text, slots.size()); fresh)
        slot_types.insert_or_assign(slot->second, t);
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
        auto result = local.type((*decl)[1]);
        auto body = boolean_term(local.expr((*decl)[2]), result);
        N entry{"definition", 0, {N{"name_" + n.text}, std::move(context), std::move(result), std::move(body)}};
        --helpers->depth;
        helpers->unit.used_definitions.insert(position);
        helpers->slots.emplace(n.text, helpers->declarations.parts.size());
        helpers->declarations.parts.push_back(std::move(entry));
    }
    N use{"use", helpers->slots.at(n.text)};
    // A copy: encoding an argument may add a definition to the list.
    const auto formals = helpers->declarations.parts[use.slot].parts[1].parts;
    for (const auto& argument : n[0].parts) {
        if (argument.form == Form::Type || argument.text == "bool" || helpers->unit.inductives.contains(argument.text))
            use.parts.push_back(type(argument));
        else if (argument.form == Form::Number)
            use.parts.push_back({"numeral", numeral(argument)});
        else if (use.parts.size() < formals.size())
            use.parts.push_back(boolean_term(expr(argument), formals[use.parts.size()]));
        else
            use.parts.push_back(expr(argument));
    }
    return use;
}

// SCHEMA-076. The innermost branch case, else the first premise, else the
// innermost enclosing guard, whose proposition is exactly the read's bound
// or key membership. The reader resolves and checks the chosen witness as
// if it had been written.
N Encode::implicit_witness(const N& collection, const N& key, const Node& n) const {
    if (construction(collection)) {
        if (auto found = witnessed(bound_of(collection, key, n)))
            return std::move(*found);
        detail::reject(n, "this read of a constructed collection needs a proof of its bound in scope: name a "
                          "premise, bind a branch case or guard it with '==>', '&&' or '?:' (SCHEMA-085)");
    }
    const N bound{"lt", 0, {key, N{"size", 0, {collection}}}};
    const N member{"contains", 0, {collection, key}};
    const auto proves = [&](const std::string& name) {
        const auto fact = facts.find(name);
        return fact != facts.end() && (fact->second == bound || fact->second == member);
    };
    std::optional<std::size_t> innermost;
    for (const auto& [name, index] : cases)
        if (proves(name) && (!innermost || index > *innermost))
            innermost = index;
    if (innermost)
        return {"case_witness", *innermost};
    std::optional<std::size_t> first;
    for (const auto& [name, index] : witnesses)
        if (proves(name) && (!first || index < *first))
            first = index;
    if (first)
        return {"witness", *first};
    for (std::size_t i = guards.size(); i-- > 0;)
        if (guards[i] == bound || guards[i] == member)
            return {"guard_witness", i};
    detail::reject(n, "this read needs a proof of 'i < size(s)' (of 'contains(m, k)' for a map) in scope: name a "
                      "premise, bind a branch case, guard it with '==>', '&&' or '?:' or write at(s, i, h) "
                      "(SCHEMA-076)");
}

// The type of an encoded value where its outermost node shows it, else an
// empty node: literals, typed binders, arithmetic, the scalar intrinsics,
// reads, calls of a function binder, definitions and choices.
N Encode::type_of(const N& value) const {
    const auto& tag = value.tag;
    if (tag == "nat_lit" || tag == "size" || tag == "natSub" || tag == "natDiv" || tag == "natMod")
        return {"natural"};
    if (tag == "int_lit" || tag == "toInt" || tag == "truncDiv" || tag == "truncMod" || tag == "euclidDiv" ||
        tag == "euclidMod")
        return {"integer"};
    if ((tag == "add" || tag == "sub" || tag == "mul") && !value.parts.empty())
        return type_of(value.parts[0]);
    if (tag == "decide")
        return {"boolean"};
    if (tag == "choice" && value.parts.size() == 3) {
        auto first = type_of(value.parts[1]);
        return first.tag.empty() ? type_of(value.parts[2]) : first;
    }
    if (tag == "ref" || tag == "call") {
        const auto found = slot_types.find(value.slot);
        if (found == slot_types.end())
            return {};
        if (tag == "ref")
            return found->second;
        return found->second.tag == "fn" ? found->second.parts.back() : N{};
    }
    if (tag == "use" && helpers && value.slot < helpers->declarations.parts.size())
        return helpers->declarations.parts[value.slot].parts[2];
    if (construction(value))
        return construction_type(value);
    if ((tag == "at" || tag == "value") && !value.parts.empty()) {
        const auto subject = type_of(value.parts[0]);
        if (tag == "value")
            return subject.tag == "fin" ? N{"natural"} : subject.tag == "subtype" ? subject.parts[0] : N{};
        if (subject.tag == "seq" || subject.tag == "sized")
            return subject.parts[0];
        return subject.tag == "map" ? subject.parts[1] : N{};
    }
    return {};
}

// SCHEMA-027. `@Z(e)` and `@N(e)` of a natural or integer value: a
// numeral is the literal, `@Z` of a natural is `toInt`, and a conversion to
// the value's own domain is the value.
N Encode::conversion(const Node& n) {
    if (n[0].form == Form::Number)
        return {n.text == "@N" ? "nat_lit" : "int_lit", number(n[0])};
    auto value = expr(n[0]);
    const auto domain = type_of(value).tag;
    check(domain == "natural" || domain == "integer", n,
          "'" + n.text + "(e)' converts a value of @N or @Z; the type of this operand is neither (SCHEMA-027)");
    if (n.text == "@Z")
        return domain == "natural" ? N{"toInt", 0, {std::move(value)}} : value;
    check(domain == "natural", n,
          "'@N(e)' of an integer, which owes '@Z(0) <= e' (SCHEMA-032), has no typed node; it is refused in a typed "
          "Law");
    return value;
}

// SCHEMA-076. The operand that matters only where the guard holds sees
// each of its conjuncts, left to right, up to the reader's 32 guards in
// scope, exactly as the reader lists them.
N Encode::guarded(const Node& n, N guard) {
    const auto outer = guards.size();
    std::vector<N> pending{std::move(guard)};
    while (!pending.empty()) {
        auto next = std::move(pending.back());
        pending.pop_back();
        if (next.tag == "and" && !next.slot && next.parts.size() == 2) {
            pending.push_back(std::move(next.parts[1]));
            pending.push_back(std::move(next.parts[0]));
        } else if (guards.size() < 32)
            guards.push_back(std::move(next));
    }
    auto result = expr(n);
    guards.resize(outer);
    return result;
}

// SCHEMA-085. A term in a position that does not observe it, such as an
// argument of a Law, a lambda body or a definition argument, is never a
// construction: the reader has no term for it.
N Encode::expr(const Node& n) {
    auto value = operand(n);
    check(!construction(value), n,
          "a collection construction is observed only through size, at, contains and '=='; it is no value of its own "
          "here, such as an argument of a Law or a function, or a lambda body (SCHEMA-085)");
    return value;
}

N Encode::operand(const Node& n) {
    return settled(encoded(n), n);
}

N Encode::encoded(const Node& n) {
    if (n.form == Form::Index || (n.form == Form::Member && (n.text.empty() || !dictionaries.contains(n.text))))
        return encoded(collection_notation(n));
    if (n.form == Form::Apply && n.text == "branch") {
        const auto& args = n[0];
        check(!names.contains(n.text) && args.parts.size() == 4 && args[1].form == Form::Name, n,
              "expected branch proof binder");
        auto guard = expr(args[0]);
        auto scoped = *this;
        detail::bind_name(scoped.names, args[1], {});
        scoped.cases.emplace(args[1].text, cases.size());
        auto otherwise = scoped;
        scoped.facts.insert_or_assign(args[1].text, guard);
        otherwise.facts.insert_or_assign(args[1].text, N{"imp", 0, {guard, N{"bottom"}}});
        auto yes = scoped.expr(args[2]);
        auto no = otherwise.expr(args[3]);
        yes = boolean_term(std::move(yes), otherwise.type_of(no));
        no = boolean_term(std::move(no), scoped.type_of(yes));
        return {"branch", 0, {std::move(guard), std::move(yes), std::move(no)}};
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
    if (n.form == Form::Conditional) {
        auto condition = expr(n[0]);
        auto yes = guarded(n[1], condition);
        auto no = guarded(n[2], negated(condition));
        yes = boolean_term(std::move(yes), type_of(no));
        no = boolean_term(std::move(no), type_of(yes));
        return {"choice", 0, {std::move(condition), std::move(yes), std::move(no)}};
    }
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
        return conversion(n);
    if (n.form == Form::Apply &&
        (n.text == "value" || n.text == "size" || n.text == "at" || n.text == "transport" ||
         detail::model_operation(n.text) || n.text == "heq" || n.text == "fst" || n.text == "snd" || n.text == "up" ||
         n.text == "down" || n.text == "holds" || n.text == "decide" || n.text == "toInt" || n.text == "pair")) {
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
                node.parts.push_back(operand(arg));
        }
        const auto collection = node.parts.empty() ? N{} : type_of(node.parts[0]);
        const bool ordered = collection.tag == "seq" || collection.tag == "sized";
        if ((n.text == "at" || n.text == "contains") && node.parts.size() >= 2 && !collection.parts.empty() &&
            (collection.tag == "set" || collection.tag == "map" || (ordered && n.text == "contains")))
            node.parts[1] = boolean_term(std::move(node.parts[1]), collection.parts[0]);
        const bool constructed = !node.parts.empty() && construction(node.parts[0]);
        if (n.text == "at" && node.parts.size() >= 2)
            check(!reads_construction(node.parts[0]) && !reads_construction(node.parts[1]), n,
                  "the collection and the index of a read read no constructed collection themselves (SCHEMA-085)");
        if (n.text == "at" && node.parts.size() == 2)
            node.parts.push_back(implicit_witness(node.parts[0], node.parts[1], n));
        else if (n.text == "at" && constructed && node.parts.size() == 3) {
            const auto fact = facts.find(n[0][2].text);
            check(fact != facts.end() && fact->second == bound_of(node.parts[0], node.parts[1], n), n[0][2],
                  "missing or mismatched proof of the bound of this read (SCHEMA-085)");
        }
        if (n.text == "size" && constructed && node.parts.size() == 1)
            return size_of(node.parts[0], n);
        if (n.text == "contains" && (constructed || ordered) && node.parts.size() == 2)
            return membership(node.parts[0], node.parts[1], guards.size(), 0, n);
        return node;
    }
    if (n.form == Form::Apply && construction(N{n.text}) && !slots.contains(n.text) && !parameters.contains(n.text))
        return construct(n);
    if (n.form == Form::Apply && structures && structures->contains(n.text)) {
        N record{"record", 0, {N{"name_" + n.text}}};
        for (const auto& arg : n[0].parts)
            record.parts.push_back(expr(arg));
        return record;
    }
    if (n.form == Form::Apply) {
        N call{"call", index(n)};
        const auto signature = slot_types.find(call.slot);
        const bool typed = signature != slot_types.end() && signature->second.tag == "fn";
        for (const auto& arg : n[0].parts) {
            auto value = expr(arg);
            const auto position = call.parts.size();
            if (typed && position + 1 < signature->second.parts.size())
                value = boolean_term(std::move(value), signature->second.parts[position]);
            call.parts.push_back(std::move(value));
        }
        return call;
    }
    if (n.form == Form::Unary && n.text == "!")
        return {"imp", 0, {expr(n[0]), N{"bottom"}}};
    if (n.form == Form::Unary && n.text == "-")
        return {"sub", 0, {N{"int_lit"}, expr(n[0])}};
    check(n.form == Form::Binary, n, "unsupported typed expression");
    auto a = operand(n[0]);
    const bool guard = n.text == "==>" || n.text == "&&" || n.text == "||";
    auto b = !guard ? operand(n[1]) : guarded(n[1], n.text == "||" ? negated(a) : a);
    if (n.text == "!=")
        return {"imp", 0, {equality(std::move(a), std::move(b), n), N{"bottom"}}};
    if (n.text == "==")
        return equality(std::move(a), std::move(b), n);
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
    check(n.text == "==>", n, "expected logical implication");
    return {"imp", 0, {a, b}};
}
} // namespace cppl::driver::math
