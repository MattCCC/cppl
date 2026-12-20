// SPEC: SCHEMA-007, SCHEMA-031, SCHEMA-032.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

struct Declarations {
    std::map<std::string, const N*> types;
    std::set<std::string> reserved;

    void visit(const N& n) {
        if (n.tag != "data") {
            for (const auto& part : n.parts)
                visit(part);
            return;
        }
        check_inductive(n);
        const auto& id = n.parts.front().tag;
        auto [it, fresh] = types.emplace(id, &n);
        if (!fresh) {
            if (*it->second != n)
                throw Invalid{"conflicting inductive declaration"};
            return;
        }
        if (!reserved.insert(id).second)
            throw Invalid{"duplicate type or constructor name"};
        for (std::size_t i = 1; i < n.parts.size(); ++i)
            if (!reserved.insert(n.parts[i].parts.front().tag).second)
                throw Invalid{"duplicate type or constructor name"};
    }
};

Telescope arm_scope(const N& type, const N& arm, const Telescope& context) {
    if (arm.slot >= type.parts.size() - 1 || arm.parts.size() != 2)
        throw Invalid{"invalid match constructor index"};
    const auto& variant = type.parts[arm.slot + 1];
    if (variant.parts.front() != arm.parts.front())
        throw Invalid{"constructor does not belong to scrutinee"};
    if (arm.tag != (variant.slot ? "step" : "arm"))
        throw Invalid{"pattern arity mismatch"};
    auto scope = context;
    if (variant.slot) {
        if (scope.size() >= kSlots)
            throw Invalid{"match binder limit"};
        scope.push_back(type);
    }
    return scope;
}

N scrutinee(const N& n, const Telescope& context) {
    if (n.slot || n.parts.empty())
        throw Invalid{"malformed match"};
    auto type = infer_type(n.parts.front(), context);
    check_inductive(type);
    if (type.parts.size() != n.parts.size())
        throw Invalid{"incomplete or excess match arms"};
    return type;
}

bool ordinary_result(const N& t) {
    return t.tag == "natural" || t.tag == "integer" || t.tag == "boolean" || t.tag == "data" || t.tag == "sized" ||
           t.tag == "seq" || t.tag == "map" || t.tag == "set" || t.tag == "rigid" || t.tag == "fiber";
}
} // namespace

void check_nominals(const SchemaNode& law) {
    Declarations{}.visit(law);
}

void check_inductive(const SchemaNode& t) {
    if (t.tag != "data" || t.slot || t.parts.size() < 2 || t.parts.size() > 129 || !identifier(t.parts[0]))
        throw Invalid{"expected a declared inductive type"};
    for (std::size_t i = 1; i < t.parts.size(); ++i) {
        const auto& v = t.parts[i];
        if (v.tag != "variant" || v.parts.size() != 1 || !identifier(v.parts[0]))
            throw Invalid{"malformed constructor"};
        if (v.slot && !(v.slot == 1 && i == 2 && t.parts.size() == 3))
            throw Invalid{"expected a nullary base and unary self successor"};
    }
}

SchemaNode constructor_type(const SchemaNode& n, const Telescope& context) {
    if (n.parts.empty())
        throw Invalid{"missing constructor type"};
    const auto& t = n.parts.front();
    check_inductive(t);
    if (n.slot >= t.parts.size() - 1)
        throw Invalid{"invalid constructor index"};
    if (n.parts.size() != t.parts[n.slot + 1].slot + 1)
        throw Invalid{"constructor arity mismatch"};
    if (n.parts.size() == 2 && infer_type(n.parts.back(), context) != t)
        throw Invalid{"successor needs a field of its own type"};
    return t;
}

SchemaNode match_type(const SchemaNode& n, const Telescope& context) {
    const auto type = scrutinee(n, context);
    std::set<std::size_t> seen;
    N result;
    for (std::size_t i = 1; i < n.parts.size(); ++i) {
        const auto& arm = n.parts[i];
        const auto scope = arm_scope(type, arm, context);
        if (!seen.insert(arm.slot).second)
            throw Invalid{"duplicate match arm"};
        auto branch = infer_type(arm.parts.back(), scope);
        if (!ordinary_result(branch))
            throw Invalid{"match must return an ordinary value"};
        // Rechecking outside the field's scope rules out an escaping
        // predecessor even inside a dependent result type.
        check_type(branch, context, false);
        if (i > 1 && result != branch)
            throw Invalid{"inconsistent match arm types"};
        result = std::move(branch);
    }
    return result;
}

void TypedDefinitions::eliminate(SchemaNode& n, const Telescope& context) {
    if (n.parts.empty())
        throw Invalid{"malformed match"};
    auto& subject = n.parts[0];
    expand(subject, context);
    const auto type = scrutinee(n, context);
    bool identity = true;
    std::size_t selected = 0;
    for (std::size_t i = 1; i < n.parts.size(); ++i) {
        auto& arm = n.parts[i];
        const auto scope = arm_scope(type, arm, context);
        auto& body = arm.parts.back();
        expand(body, scope);
        N rebuilt{"ctor", arm.slot, {type}};
        if (arm.tag == "step")
            rebuilt.parts.push_back({"ref", context.size()});
        identity &= body == rebuilt;
        if (arm.slot == subject.slot)
            selected = i;
    }
    const auto expected = match_type(n, context);
    if (!identity && subject.tag != "ctor")
        return;
    N result;
    if (identity)
        result = subject;
    else {
        const auto& arm = n.parts.at(selected);
        result = arm.tag == "step" ? rebase(arm.parts.back(), context.size(), context.size(), &subject.parts[1])
                                   : arm.parts.back();
    }
    if (infer_type(result, context) != expected)
        throw Invalid{"match result type mismatch"};
    charge(result, 0);
    n = std::move(result);
}
} // namespace cppl::artifact::detail
