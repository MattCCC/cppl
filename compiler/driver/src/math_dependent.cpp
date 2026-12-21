// SPEC: SCHEMA-009, SCHEMA-010, SCHEMA-011
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <charconv>
#include <cstddef>
#include <memory>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::math::detail {
namespace {
bool scalar(const Type& type) {
    return type.kind == Kind::Natural || type.kind == Kind::Integer || type.kind == Kind::Boolean;
}
unsigned level_literal(const Node& n) {
    unsigned level = 0;
    const auto* end = n.text.data() + n.text.size();
    const auto result = std::from_chars(n.text.data(), end, level);
    check(n.form == Form::Number && result.ec == std::errc{} && result.ptr == end && level <= 255, n,
          "invalid lift level");
    return level;
}
// Keep decisions in the scalar fragment. Even a quantified formula
// nested inside a call to a definition cannot be reflected implicitly.
bool decidable(const Node& n, const Scope& scope) {
    // SCHEMA-028. The already type-checked projection observes only the
    // scalar carrier. The binder's refinement stays in the Law's domain.
    if (n.form == Form::Apply && (n.text == "value" || n.text == "size") && n.parts.size() == 1 &&
        n[0].parts.size() == 1 && n[0][0].form == Form::Name) {
        const auto binding = scope.find(n[0][0].text);
        if (binding == scope.end())
            return false;
        const auto& type = binding->second->type;
        if (n.text == "size")
            return type.kind == Kind::Sequence || type.kind == Kind::Sized;
        return type.kind == Kind::Subtype && type.parts.size() == 1 && scalar(type.parts.front());
    }
    if (n.form == Form::Name && n.text != "true" && n.text != "false") {
        const auto binding = scope.find(n.text);
        return binding != scope.end() && scalar(binding->second->type);
    }
    if (n.form == Form::Apply && n.text != "@N" && n.text != "@Z" && n.text != "toInt" &&
        !(model_operation(n.text) && n.text != "contains"))
        return false;
    if (n.form == Form::Forall || n.form == Form::Exists || n.form == Form::Member || n.form == Form::Match)
        return false;
    for (const auto& part : n.parts)
        if (!decidable(part, scope))
            return false;
    return true;
}
} // namespace
bool model_operation(const std::string& name) {
    return name == "natSub" || name == "natDiv" || name == "natMod" || name == "truncDiv" || name == "truncMod" ||
           name == "euclidDiv" || name == "euclidMod" || name == "contains";
}
bool intrinsic_name(const std::string& name) {
    if (model_operation(name) || name == "size" || name == "at")
        return true;
    return name == "value" || name == "fst" || name == "snd" || name == "transport" || name == "toInt" ||
           name == "up" || name == "down" || name == "heq" || name == "decide" || name == "holds" || name == "branch";
}
bool Elaborator::dependent_binder(const Node& binder, Scope& scope, std::vector<std::string>& params,
                                  std::vector<std::string>& guards, const Node& actuals, std::size_t& index) {
    const auto& ty = binder[0];
    if (ty.form == Form::Name) {
        const auto decl = declarations_.find(ty.text);
        if (decl == declarations_.end() || decl->second->form != Form::Quotient)
            return false;
        check(!scope.contains(ty.text), ty, "ambiguous quotient type");
        used_.insert(ty.text);
        const auto type = resolve((*decl->second)[0][0][0], {});
        auto id = fresh();
        params.push_back(type.carrier() + " " + id);
        bind_name(scope, binder, term({Kind::Quotient, ty.text, {type}}, id));
        return true;
    }
    if (ty.form != Form::Type)
        return false;
    if (ty.text == "@Pi") {
        check(index < actuals.parts.size() && !ty[0].parts.empty(), ty, "expected dependent function");
        const auto& lambda = actuals[index++];
        check(lambda.form == Form::Lambda && lambda[0].parts.size() == ty[0].parts.size(), lambda,
              "dependent lambda arity");
        auto fn = std::make_shared<Value>(Value{{Kind::Dependent}, {}, &lambda, scope, nullptr, &ty});
        (void)dependent_call(*fn, nullptr, {});
        bind_name(scope, binder, std::move(fn));
        return true;
    }
    if (ty.text == "@Fin") {
        const auto length = require_type(evaluate(ty[0], scope), {Kind::Natural}, ty);
        const auto id = fresh();
        params.push_back("@N " + id);
        guards.push_back("(" + id + " < " + length->text + ")");
        bind_name(scope, binder, term({Kind::Subtype, id, {{Kind::Natural}}}, id));
        return true;
    }
    if (ty.text != "@Subtype" && ty.text != "@Sigma")
        return false;
    check(ty[0].parts.size() == 1, ty, "expected one domain binder");
    const auto& first = ty[0][0];
    const auto domain = resolve(first[0], scope);
    Scope local = scope;
    introduce(first, domain, local, params, guards);
    auto lhs = local.at(first.text);
    if (ty.text == "@Subtype") {
        check(scalar(domain), first, "expected scalar subtype");
        const auto guard = require_type(evaluate(ty[1], local), {Kind::Proposition}, ty);
        guards.push_back("(" + guard->text + ")");
        bind_name(scope, binder, term({Kind::Subtype, lhs->text, {domain}}, lhs->text));
    } else {
        const auto range = resolve(ty[1], local);
        const Node field{Form::Binder, "@second", ty.line};
        introduce(field, range, local, params, guards);
        Scope components{{"fst", lhs}, {"snd", local.at(field.text)}};
        bind_name(scope, binder, std::make_shared<Value>(Value{{Kind::Pair}, {}, nullptr, std::move(components)}));
    }
    return true;
}

Ptr Elaborator::dependent_call(const Value& fn, const Node* args, const Scope& scope) {
    const auto& signature = *fn.signature;
    const auto& lambda = *fn.body;
    check(!args || args->parts.size() == signature[0].parts.size(), lambda, "dependent call arity");
    auto expected = fn.capture;
    Scope actual;
    for (std::size_t i = 0; i < signature[0].parts.size(); ++i) {
        const auto& domain = signature[0][i];
        const auto& param = lambda[0][i];
        const auto ty = resolve(domain[0], expected);
        check(ty.dynamic() && ty == resolve(param[0], actual), param, "dependent domain mismatch");
        auto item = args ? supplied((*args)[i], ty, scope) : term(ty, fresh());
        bind_name(expected, domain, item);
        bind_name(actual, param, std::move(item));
    }
    const auto result = resolve(signature[1], expected);
    check(result.dynamic() || result.kind == Kind::Proposition, signature, "invalid dependent result");
    return require_type(evaluate(lambda[1], actual), result, lambda);
}

Ptr Elaborator::intrinsic(const Node& node, const Scope& scope) {
    const auto& args = node[0];
    const auto& op = node.text;
    // SCHEMA-013. Partial C++L operations remain inside their guards.
    // The correction agrees with the pinned Int.ediv and Int.emod bridges.
    if (model_operation(op)) {
        check(args.parts.size() == 2, node, "binary model operation arity");
        bool natural = op.starts_with("nat");
        Type type{natural ? Kind::Natural : Kind::Integer};
        const auto a = require_type(evaluate(args[0], scope), type, args[0])->text;
        const auto b = require_type(evaluate(args[1], scope), type, args[1])->text;
        if (op == "natSub")
            return term(type, "((" + a + " < " + b + ") ? @N(0) : (" + a + " - " + b + "))");
        const bool div = op.ends_with("Div");
        const std::string zero = natural ? "@N(0)" : "@Z(0)";
        const auto rem = "(" + a + " % " + b + ")";
        auto body = div ? "(" + a + " / " + b + ")" : rem;
        if (op.starts_with("euclid")) {
            const auto fix = div ? "@Z(1)" : b;
            const auto amount = "((" + b + " > @Z(0)) ? " + fix + " : (-" + fix + "))";
            body = "(((" + a + " < @Z(0)) && (" + rem + " != @Z(0))) ? (" + body + (div ? " - " : " + ") + amount +
                   ") : " + body + ")";
        }
        return term(type, "((" + b + " == " + zero + ") ? " + (div ? zero : a) + " : " + body + ")");
    }
    const std::size_t count = op == "branch"                                    ? 4
                              : op == "transport" || op == "up" || op == "down" ? 3
                              : op == "heq"                                     ? 2
                                                                                : 1;
    check(args.parts.size() == count, node, "mathematical operation arity");
    const auto first = evaluate(args[0], scope);
    const auto& ty = first->type;
    if (op == "fst" || op == "snd") {
        check(ty.kind == Kind::Pair, node, "expected dependent pair");
        return first->capture.at(op);
    }
    if (op == "value") {
        check(ty.kind == Kind::Subtype, node, "expected subtype or finite index");
        return term(ty.parts[0], first->text);
    }
    if (op == "toInt") {
        check(ty.kind == Kind::Natural, node, "expected natural");
        return term({Kind::Integer}, "@Z(" + first->text + ")");
    }
    if (op == "transport") {
        check(ty.kind == Kind::Sized, node, "expected exact-size sequence");
        const auto index = require_type(evaluate(args[1], scope), {Kind::Natural}, node);
        const auto it = scope.find(args[2].text);
        check(args[2].form == Form::Name && it != scope.end() && it->second->type.kind == Kind::Evidence &&
                  it->second->text == "(" + ty.name + " == " + index->text + ")",
              args[2], "missing index equality");
        return term({Kind::Sized, index->text, ty.parts}, first->text);
    }
    if (op == "heq") {
        check(ty.dynamic(), node, "heterogeneous equality requires identical carriers");
        const auto right = require_type(evaluate(args[1], scope), ty, node);
        return value_equality(*first, *right, node, false);
    }
    if (op == "up" || op == "down") {
        const unsigned from = level_literal(args[1]), to = level_literal(args[2]);
        check(from == 0 && to > from, node, "invalid level pair");
        if (op == "up") {
            check(ty.dynamic(), node, "expected level-zero value");
            return term({Kind::Lifted, {}, {ty}, to}, first->text);
        }
        check(ty.kind == Kind::Lifted && ty.level == to, node, "lift carrier mismatch");
        return term(ty.parts[0], first->text);
    }
    if (op == "holds") {
        check(ty.kind == Kind::Boolean, node, "expected Boolean");
        return term({Kind::Proposition}, first->text);
    }
    check(ty.kind == Kind::Proposition, node, "expected proposition");
    if (op == "decide") {
        check(decidable(args[0], scope), node, "unsupported decision");
        return term({Kind::Boolean}, first->text);
    }
    check(op == "branch" && args[1].form == Form::Name, node, "expected branch proof binder");
    auto yes = scope, no = scope;
    bind_name(yes, args[1], term({Kind::Evidence}, first->text));
    bind_name(no, args[1], term({Kind::Evidence}, "(!" + first->text + ")"));
    const auto left = evaluate(args[2], yes);
    const auto right = require_type(evaluate(args[3], no), left->type, node);
    check(left->type.dynamic(), node, "branch must produce a value");
    return term(left->type, "(" + first->text + " ? " + left->text + " : " + right->text + ")");
}
} // namespace cppl::driver::math::detail
