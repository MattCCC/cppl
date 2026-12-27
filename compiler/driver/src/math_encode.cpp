// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030, SCHEMA-076, SCHEMA-077, SCHEMA-087
#include "math_encode.hpp"

#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_notation.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"
#include "math_typed_quotient.hpp"

#include <algorithm>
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

// A type that names no binder is the same type wherever it is written.
bool closed(const N& type) {
    const auto& tag = type.tag;
    if (tag == "rigid" || tag == "ref" || tag == "call" || tag == "local" || tag == "fiber" || tag == "base" ||
        tag == "member" || tag == "invoke")
        return false;
    return std::ranges::all_of(type.parts, closed);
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
        local.representatives = true;
        const auto value = local.seen(result);
        auto body = boolean_term(local.expr((*decl)[2], value), value);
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
        // COLLECTION-002. A collection literal is a value, not its type.
        const bool written_type = argument.form == Form::Type && !collection_literal(argument);
        if (written_type || argument.text == "bool" || helpers->unit.inductives.contains(argument.text))
            use.parts.push_back(type(argument));
        else if (argument.form == Form::Number)
            use.parts.push_back({"numeral", numeral(argument)});
        else if (use.parts.size() < formals.size()) {
            // The type of a formal is written in the scope of the
            // definition: it types `{}` here only where it names no binder.
            const auto formal = seen(formals[use.parts.size()]);
            use.parts.push_back(boolean_term(expr(argument, closed(formal) ? formal : N{}), formal));
        } else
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
        const auto bound = bound_of(collection, key, n);
        if (auto found = witnessed(bound))
            return std::move(*found);
        // SCHEMA-076, SCHEMA-085. Membership after erase is a conjunction.
        // Short-circuiting places its conjuncts in consecutive guard slots.
        // Reconstruct the whole bound at the depth where it was stated,
        // keeping the last slot for the enclosing comparison check.
        if (bound.tag == "and" && !guards.empty())
            if (auto found = stated(collection, key, nullptr, n, false))
                return std::move(*found);
        if (bound.tag == "lt")
            if (auto found = witnessed(bound_of(collection, key, n, true)))
                return std::move(*found);
        // COLLECTION-003. Below a numeral size, a smaller numeral needs no
        // fact, nor does the value of a finite index of exactly that many
        // positions (SCHEMA-029). A collection of numeral size is read by
        // its cases alone, so this witness never reaches the certificate.
        if (bound.tag == "lt" && bound.parts.size() == 2 && bound.parts[1].tag == "nat_lit") {
            const auto& index = bound.parts[0];
            if (index.tag == "nat_lit" && index.slot < bound.parts[1].slot)
                return N{"evident_witness"};
            if (index.tag == "value" && index.parts.size() == 1 &&
                type_of(index.parts[0]) == N{"fin", 0, {bound.parts[1]}})
                return N{"evident_witness"};
        }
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
        auto declared = seen(found->second);
        if (tag == "ref")
            return declared;
        return declared.tag == "fn" ? declared.parts.back() : N{};
    }
    if (tag == "use" && helpers && value.slot < helpers->declarations.parts.size())
        return seen(helpers->declarations.parts[value.slot].parts[2]);
    if (construction(value))
        return construction_type(value);
    // RFC 0068. A collection term states its own type.
    if (!value.slot && (tag == "sequence_of" || tag == "set_of") && !value.parts.empty())
        return {tag == "set_of" ? "set" : "seq", 0, {value.parts[0]}};
    if (!value.slot && tag == "map_of" && value.parts.size() >= 2)
        return {"map", 0, {value.parts[0], value.parts[1]}};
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
N Encode::guarded(const Node& n, N guard, const N& expected) {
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
    auto result = expr(n, expected);
    guards.resize(outer);
    return result;
}

// SCHEMA-086. The declared type of a quotient value names an entry of the
// statement's definitions, which holds the carrier.
N Encode::seen(const N& type) const {
    return representatives && type.tag == "quot" ? helpers->declarations.parts.at(type.slot).parts.at(2) : type;
}

N Encode::evidence_term(const Node& n) {
    representatives = true;
    return expr(n);
}

// SCHEMA-085, RFC 0068. A term in a position that does not observe it, such
// as an argument of a Law, a lambda body or a definition argument, is never
// a construction: there it is the collection term it denotes.
N Encode::expr(const Node& n) {
    return expr(n, N{});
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
        // COLLECTION-002. `{}` in one arm takes the type of the other.
        N yes, no;
        if (args[2].form == Form::List) {
            no = otherwise.expr(args[3]);
            yes = scoped.expr(args[2], otherwise.type_of(no));
        } else {
            yes = scoped.expr(args[2]);
            no = otherwise.expr(args[3], scoped.type_of(yes));
        }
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
        // COLLECTION-002. `{}` in one arm takes the type of the other.
        N yes, no;
        if (n[1].form == Form::List) {
            no = guarded(n[2], negated(condition));
            yes = guarded(n[1], condition, type_of(no));
        } else {
            yes = guarded(n[1], condition);
            no = guarded(n[2], negated(condition), type_of(yes));
        }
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
    if (collection_literal(n))
        return literal_value(n);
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
            (collection.tag == "set" || collection.tag == "map" || (ordered && n.text == "contains"))) {
            // COLLECTION-004, RFC 0068. A key or an element is a value: `{}`
            // is the empty collection of its type and a construction the
            // collection term it denotes.
            const auto& key = collection.parts[0];
            node.parts[1] = boolean_term(empty_of(std::move(node.parts[1]), key), key);
            if (construction(node.parts[1]))
                node.parts[1] = collection_value(node.parts[1], n[0][1]);
        }
        const bool constructed = !node.parts.empty() && construction(node.parts[0]);
        // COLLECTION-001. A read whose collection or index reads a
        // constructed collection, whether or not it reads one itself.
        if (n.text == "at" && node.parts.size() >= 2 &&
            (reads_construction(node.parts[0]) || reads_construction(node.parts[1])))
            return dependent_read(std::move(node), n);
        if (n.text == "at" && node.parts.size() == 2)
            node.parts.push_back(implicit_witness(node.parts[0], node.parts[1], n));
        else if (n.text == "at" && constructed && node.parts.size() == 3) {
            const auto fact = facts.find(n[0][2].text);
            check(fact != facts.end() && (fact->second == bound_of(node.parts[0], node.parts[1], n) ||
                                          fact->second == bound_of(node.parts[0], node.parts[1], n, true)),
                  n[0][2], "missing or mismatched proof of the bound of this read (SCHEMA-085)");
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
        // A copy: encoding an argument that binds a variable replaces the
        // slot types, so no reference into them survives it.
        const auto found = slot_types.find(call.slot);
        N signature = found != slot_types.end() ? seen(found->second) : N{};
        if (signature.tag != "fn")
            signature = N{};
        for (const auto& arg : n[0].parts) {
            const auto position = call.parts.size();
            if (position + 1 < signature.parts.size()) {
                const auto& formal = signature.parts[position];
                call.parts.push_back(boolean_term(expr(arg, formal), formal));
            } else
                call.parts.push_back(expr(arg));
        }
        return call;
    }
    if (n.form == Form::Unary && n.text == "!")
        return {"imp", 0, {expr(n[0]), N{"bottom"}}};
    if (n.form == Form::Unary && n.text == "-")
        return {"sub", 0, {N{"int_lit"}, expr(n[0])}};
    check(n.form != Form::Number, n,
          "a numeral of a mathematical Law is written with its domain, as '@N(" + n.text + ")' or '@Z(" + n.text +
              ")' (SCHEMA-027)");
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
