// SPEC: SCHEMA-002, SCHEMA-004, SCHEMA-005, SCHEMA-006
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::detail {
// SCHEMA-029, CXXTYPE-016. Equality of collection carriers is extensional.
// Only the formal Eq proposition has that meaning in the projected Law.
Ptr value_equality(const Value& left, const Value& right, const Node& node, bool negated) {
    check(left.type == right.type && left.type.dynamic(), node, "equality requires values of one type");
    const auto kind = left.type.kind;
    if (kind == Kind::Sequence || kind == Kind::Sized || kind == Kind::Set || kind == Kind::Map) {
        auto eq = "Eq<" + left.type.carrier() + ">(" + left.text + ", " + right.text + ")";
        return term({Kind::Proposition}, negated ? "(!" + eq + ")" : eq);
    }
    return term({Kind::Proposition}, "(" + left.text + (negated ? " != " : " == ") + right.text + ")");
}
namespace {
bool number(const Type& type) {
    return type.kind == Kind::Natural || type.kind == Kind::Integer;
}
bool sequence(const Type& type) {
    return type.kind == Kind::Sequence || type.kind == Kind::Sized;
}
Ptr binary(const Node& node, const Value& left, const Value& right) {
    check(left.type == right.type, node, "operands have different types");
    const auto& op = node.text;
    Type result{Kind::Proposition};
    if (op == "+" || op == "-" || op == "*") {
        check(number(left.type) && (op != "-" || left.type.kind == Kind::Integer), node,
              "arithmetic requires a total numeric operation");
        result = left.type;
    } else if (op == "==" || op == "!=") {
        return value_equality(left, right, node, op == "!=");
    } else if (op == "<" || op == ">" || op == "<=" || op == ">=") {
        check(number(left.type), node, "order requires numeric operands");
    } else {
        check(left.type.kind == Kind::Proposition, node, "expected propositions");
    }
    return term(std::move(result), "(" + left.text + " " + op + " " + right.text + ")");
}
} // namespace

Ptr Elaborator::observation(const Node& node, const Scope& scope) {
    const Node& args = node[0];
    // SCHEMA-014. A lookup discharges only the membership of this
    // exact map and this exact key. The guard stays in the emitted Law.
    const bool membership = node.text == "contains";
    check(args.parts.size() == (membership ? 2U : node.text == "size" ? 1U : 3U), node, "collection observation arity");
    auto seq = evaluate(args[0], scope);
    if (membership || seq->type.kind == Kind::Map) {
        check((membership && (seq->type.kind == Kind::Set || seq->type.kind == Kind::Map)) ||
                  (node.text == "at" && seq->type.kind == Kind::Map),
              node, "expected set or map membership or map lookup");
        const auto key = require_type(evaluate(args[1], scope), seq->type.parts[0], args[1]);
        const auto pair = "(" + seq->text + ", " + key->text + ")";
        if (membership)
            return term({Kind::Proposition}, "contains" + pair);
        const auto proof = scope.find(args[2].text);
        check(args[2].form == Form::Name && proof != scope.end() && proof->second->type.kind == Kind::Evidence &&
                  proof->second->text == "contains" + pair,
              args[2], "missing or mismatched membership proof");
        return term(seq->type.parts[1], "at" + pair);
    }
    check(sequence(seq->type), node, "expected sequence");
    const std::string length = "size(" + seq->text + ")";
    if (node.text == "size")
        return term({Kind::Natural}, length);
    auto index = require_type(evaluate(args[1], scope), {Kind::Natural}, args[1]);
    const auto proof = scope.find(args[2].text);
    check(args[2].form == Form::Name && proof != scope.end() && proof->second->type.kind == Kind::Evidence &&
              proof->second->text == "(" + index->text + " < " + length + ")",
          args[2], "missing or mismatched index proof");
    return term(seq->type.parts[0], "at(" + seq->text + ", " + index->text + ")");
}
Ptr Elaborator::quantified(const Node& node, const Scope& scope) {
    auto local = scope;
    std::vector<std::string> params, guards;
    check(!node[0].parts.empty(), node, "empty quantifier");
    for (const auto& item : node[0].parts)
        introduce(item, resolve(item[0], local), local, params, guards);
    auto body = require_type(evaluate(node[1], local), {Kind::Proposition}, node[1])->text;
    if (!guards.empty())
        body = "((" + combine(guards, " && ") + ") " + (node.form == Form::Forall ? "->" : "&&") + " " + body + ")";
    return term({Kind::Proposition}, "(" + node.text + " (" + combine(params, ", ") + ") { " + body + " })");
}
Ptr Elaborator::evaluate(const Node& node, const Scope& scope) {
    Frame frame(*this, node);
    auto value = expression(node, scope);
    check(value->text.size() <= fuel_, node, "math expansion budget");
    fuel_ -= value->text.size();
    return value;
}
Ptr Elaborator::expression(const Node& node, const Scope& scope) {
    if (node.form == Form::Name && (node.text == "true" || node.text == "false"))
        return term({Kind::Proposition}, node.text);
    if (node.form == Form::Forall || node.form == Form::Exists) {
        check(!universal_, node, "quantified parametric body needs a general eliminator");
        return quantified(node, scope);
    }
    if (node.form == Form::Match)
        return match_value(node, scope);
    if (node.form == Form::Unary) {
        Type type{node.text == "!" ? Kind::Proposition : Kind::Integer};
        const auto operand = require_type(evaluate(node[0], scope), type, node);
        return term(type, "(" + node.text + operand->text + ")");
    }
    if (node.form == Form::Binary) {
        const auto left = evaluate(node[0], scope);
        const auto right = evaluate(node[1], scope);
        if (left->type.kind == Kind::Quotient) {
            check(left->type == right->type && (node.text == "==" || node.text == "!="), node,
                  "invalid quotient operation");
            auto eq = relation(*declarations_.at(left->type.name), left, right);
            return node.text == "==" ? eq : term({Kind::Proposition}, "(!" + eq->text + ")");
        }
        return binary(node, *left, *right);
    }
    if (node.form == Form::Conditional) {
        auto condition = require_type(evaluate(node[0], scope), {Kind::Proposition}, node);
        auto yes = evaluate(node[1], scope);
        auto no = require_type(evaluate(node[2], scope), yes->type, node);
        check(yes->type.dynamic(), node, "conditional requires value arms");
        return term(yes->type, "(" + condition->text + " ? " + yes->text + " : " + no->text + ")");
    }
    if (node.form == Form::Apply && (node.text == "@N" || node.text == "@Z")) {
        check(node[0].form == Form::Number && node[0].text.size() <= 18, node, "numeral limit");
        return term({node.text == "@N" ? Kind::Natural : Kind::Integer}, node.text + "(" + node[0].text + ")");
    }
    check(node.form == Form::Name || node.form == Form::Member || node.form == Form::Apply, node,
          "expected expression");
    if (const auto item = scope.find(node.text); item != scope.end()) {
        const auto& value = item->second;
        if (node.form == Form::Name)
            return value;
        if (node.form == Form::Member) {
            check(value->type.kind == Kind::Dictionary, node, "expected operation dictionary");
            const auto field = value->capture.find(node[0].text);
            check(field != value->capture.end(), node[0], "unknown structure field");
            if (node.parts.size() == 1)
                return field->second;
            return apply(field->second, node[1], scope);
        }
        check(!intrinsic_name(node.text), node, "ambiguous intrinsic");
        return apply(value, node[0], scope);
    }
    if (node.form == Form::Apply && (node.text == "size" || node.text == "at" || node.text == "contains"))
        return observation(node, scope);
    if (node.form == Form::Apply && intrinsic_name(node.text))
        return intrinsic(node, scope);
    if (const auto d = declarations_.find(node.text);
        d != declarations_.end() && d->second->form == Form::Lift && node.form == Form::Apply) {
        check(node[0].parts.size() == 1, node, "lift arity");
        used_.insert(node.text);
        return lifted(*d->second, evaluate(node[0][0], scope));
    }
    if (auto it = constructors_.find(node.text); it != constructors_.end())
        return construct(node, *it->second, scope);
    if (const auto it = declarations_.find(node.text);
        it != declarations_.end() && it->second->form == Form::Definition && node.form == Form::Apply)
        return definition(*it->second, node[0], scope);
    reject(node, "unbound mathematical expression");
}

Ptr Elaborator::apply(const Ptr& fn, const Node& args, const Scope& scope) {
    // SCHEMA-069. A graph may be used only by application. Repeated inputs
    // use one map, so congruence is a checked property of ordinary lookup.
    if (fn->type.kind == Kind::Graph) {
        check(args.parts.size() == 1, args, "wrong function arity");
        const auto key = require_type(evaluate(args[0], scope), fn->type.parts[0], args[0]);
        const auto pair = "(" + fn->text + ", " + key->text + ")";
        if (observed_.insert(pair).second)
            observations_.push_back("contains" + pair);
        return term(fn->type.parts[1], "at" + pair);
    }
    if (fn->type.kind == Kind::Dependent)
        return dependent_call(*fn, &args, scope);
    check(fn->type.kind == Kind::Function && fn->type.parts.size() == args.parts.size() + 1, args,
          "function arity mismatch");
    auto local = fn->capture;
    for (std::size_t i = 0; i < args.parts.size(); ++i) {
        auto actual = supplied(args[i], fn->type.parts[i], scope);
        if (fn->body)
            bind_name(local, (*fn->body)[0][i], actual);
    }
    // A symbolic function is used only while validating a lambda signature.
    // It never enters a specialization.
    if (!fn->body)
        return term(fn->type.parts.back(), fresh());
    return supplied((*fn->body)[1], fn->type.parts.back(), local);
}
Ptr Elaborator::abstraction(const Node& node, const Type& type, const Scope& scope) {
    const bool family = node.form == Form::Family;
    check(type.kind == (family ? Kind::Family : Kind::Function), node, "wrong abstraction kind");
    check(node[0].parts.size() == (family ? 1 : type.parts.size() - 1), node, "lambda arity mismatch");
    auto local = scope;
    for (std::size_t i = 0; i < node[0].parts.size(); ++i) {
        const auto& binder = node[0][i];
        const auto arg = resolve(binder[0], scope);
        check(arg == type.parts[i], binder, "wrong lambda parameter type");
        if (family && arg.kind == Kind::Universe) {
            Type witness = arg.level == 0 ? Type{Kind::Natural} : Type{Kind::Universe, {}, {}, arg.level - 1};
            bind_name(local, binder,
                      std::make_shared<Value>(Value{arg, {}, nullptr, {}, std::make_shared<Type>(witness)}));
        } else
            bind_name(local, binder, term(arg, fresh()));
    }
    // This probe also rejects unbound names in unused abstractions. Each real
    // application checks the entire body again at its actual arguments.
    if (family)
        check(resolve(node[1], local).dynamic(), node, "family must return a value type");
    else
        (void)supplied(node[1], type.parts.back(), local);
    return std::make_shared<Value>(Value{type, {}, &node, scope});
}
Ptr Elaborator::dictionary(const Node& node, const Type& type, const Scope& scope) {
    check(node.text == type.name, node, "wrong dictionary name");
    const auto& decl = *declarations_.at(type.name);
    used_.insert(type.name);
    check(decl.parts.size() == node[0].parts.size() + 1, node, "dictionary arity");
    Scope fields, types;
    bind_name(types, decl[0],
              std::make_shared<Value>(Value{{Kind::Universe}, {}, nullptr, {}, std::make_shared<Type>(type.parts[0])}));
    for (std::size_t j = 1; j < decl.parts.size(); ++j) {
        const auto& field = decl[j];
        const auto field_type = resolve(field[0], types);
        check(field_type.dynamic() || field_type.kind == Kind::Function, field, "invalid structure field");
        bind_name(fields, field, supplied(node[0][j - 1], field_type, scope));
    }
    return std::make_shared<Value>(Value{type, {}, nullptr, std::move(fields)});
}
Ptr Elaborator::definition(const Node& decl, const Node& args, const Scope& scope) {
    check(decl[0].parts.size() == args.parts.size(), decl, "definition arity");
    used_.insert(decl.text);
    Scope local;
    for (std::size_t i = 0; i < args.parts.size(); ++i) {
        const auto& binder = decl[0][i];
        bind_name(local, binder, supplied(args[i], resolve(binder[0], local), scope));
    }
    const auto result = resolve(decl[1], local);
    check(result.dynamic() || result.kind == Kind::Proposition || result.kind == Kind::Function, decl,
          "invalid definition result");
    return supplied(decl[2], result, local);
}
} // namespace cppl::driver::math::detail
