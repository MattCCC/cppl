// SPEC: SCHEMA-007, SCHEMA-031, SCHEMA-032.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <map>
#include <ranges>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

struct Declarations {
    std::map<std::string, const N*> structures;
    std::map<std::string, const N*> types;
    std::set<std::string> reserved;

    void visit(const N& n) {
        if (n.tag == "dict") {
            if (n.parts.size() < 3 || !identifier(n.parts[0]))
                throw Invalid{"invalid structure declaration"};
            const auto& name = n.parts[0].tag;
            const auto [it, first] = structures.emplace(name, &n);
            if ((first && !reserved.insert(name).second) || (!first && !same_structure(*it->second, n)))
                throw Invalid{"inconsistent structure declaration"};
        }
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
        const bool successor = v.slot == 1 && i == 2 && t.parts.size() == 3;
        if (v.slot && !successor)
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
        if (!ordinary(branch))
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

namespace {
// All free data references use absolute telescope slots. A fresh match
// field or lambda parameter has an index beyond the entire telescope.
bool mentions(const N& n, std::size_t slot) {
    if (n.tag == "ref" && n.slot == slot)
        return true;
    for (const auto& child : n.parts)
        if (mentions(child, slot))
            return true;
    return false;
}

struct Cases {
    const Telescope& context;
    TypedDefinitions conversions{};
    std::size_t remaining{kNodes * 4};
    bool split = false;

    void charge() {
        if (!remaining)
            throw Invalid{"constructor case expansion limit"};
        --remaining;
    }

    N replace(const N& n, std::size_t slot, const N& constructor) {
        charge();
        if (n.tag == "ref" && n.slot == slot) {
            // The type and its constructor names also count towards the
            // budget. The new predecessor is never substituted recursively.
            const auto& type = context[slot];
            const auto cost = 2 * type.parts.size() + constructor.parts.size();
            if (cost > remaining)
                throw Invalid{"constructor case expansion limit"};
            remaining -= cost;
            return constructor;
        }
        N out{n.tag, n.slot};
        for (const auto& child : n.parts)
            out.parts.push_back(replace(child, slot, constructor));
        return out;
    }

    N branches(const N& sequent, std::size_t slot, std::size_t first, std::size_t end) {
        charge();
        if (end - first > 1) {
            const auto middle = first + (end - first) / 2;
            N both{"and"};
            both.parts.push_back(branches(sequent, slot, first, middle));
            both.parts.push_back(branches(sequent, slot, middle, end));
            return both;
        }
        const auto& type = context[slot];
        N constructor{"ctor", first, {type}};
        if (type.parts[first + 1].slot == 1)
            constructor.parts.push_back({"ref", slot});
        auto result = replace(sequent, slot, constructor);
        conversions.expand(result, context);
        return specialize(std::move(result), slot + 1);
    }

    N specialize(N sequent, std::size_t start) {
        for (std::size_t i = start; i < context.size(); ++i) {
            if ((context[i].tag != "data" && context[i].tag != "boolean") || !mentions(sequent, i))
                continue;
            for (std::size_t j = i + 1; j < context.size(); ++j)
                if (mentions(context[j], i))
                    throw Invalid{"dependent constructor case domain"};
            split = true;
            if (context[i].tag == "boolean") {
                // SCHEMA-007. `bool` has exactly the two values true and false.
                N both{"and"};
                for (const auto* truth : {"top", "bottom"})
                    both.parts.push_back(specialize(replace(sequent, i, N{"decide", 0, {N{truth}}}), i + 1));
                return both;
            }
            return branches(sequent, i, 0, context[i].parts.size() - 1);
        }
        return sequent;
    }
};
} // namespace

bool split_requested(const SchemaNode& edge, bool numeric) {
    if (edge.tag != "cases")
        return false;
    if (!numeric && edge.slot == 0 && edge.parts.empty())
        return true;
    throw Invalid{"malformed structural case request"};
}

void constructor_cases(const Telescope& context, Telescope& hypotheses, N& goal) {
    // Split the complete implication. Leaving H(c) in scope while proving
    // H(Succ(c)) -> P(Succ(c)) would give the step an unrelated assumption.
    for (auto& hypothesis : std::views::reverse(hypotheses)) {
        N implication{"imp"};
        implication.parts.push_back(std::move(hypothesis));
        implication.parts.push_back(std::move(goal));
        goal = std::move(implication);
    }
    hypotheses.clear();
    Cases cases{context};
    goal = cases.specialize(std::move(goal), 0);
    if (!cases.split)
        throw Invalid{"missing constructor case subject"};
}
} // namespace cppl::artifact::detail
