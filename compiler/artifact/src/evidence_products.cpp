// SPEC: SCHEMA-004, SCHEMA-023, SCHEMA-063, SCHEMA-067, INDUCT-001.
// Reconstruct the exact universally quantified equations and check
// permutations of typed factors. Sorting never decides carrier equality.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;
void require(bool ok) {
    if (!ok)
        throw Invalid{"invalid product reduction"};
}
N and_also(N a, N b) {
    return {"and", 0, {std::move(a), std::move(b)}};
}
N all(const N& type, N body) {
    return {"all", 0, {type, std::move(body)}};
}
N equal(N a, N b) {
    return {"eq", 0, {std::move(a), std::move(b)}};
}
bool independent(const N& term, std::size_t parameter) {
    if (term.tag == "ref" && term.slot == parameter)
        return false;
    return std::ranges::all_of(term.parts, [&](const N& child) { return independent(child, parameter); });
}

struct Product {
    const Telescope& context;
    const Telescope& premises;
    std::size_t slot{};
    N operation;
    N unit;
    N type;
    N x{"ref", context.size()}, y{"ref", context.size() + 1}, z{"ref", context.size() + 2};

    N op(const N& a, const N& b) const {
        return {"invoke", slot, {operation, a, b}};
    }
    N required(N fact) const {
        require(std::ranges::find(premises, fact) != premises.end());
        return fact;
    }
    N identity() const {
        return and_also(required(all(type, equal(op(unit, x), x))), required(all(type, equal(op(x, unit), x))));
    }
    N associative() const {
        return and_also(required(all(type, all(type, all(type, equal(op(op(x, y), z), op(x, op(y, z))))))),
                        required(all(type, all(type, equal(op(x, y), op(y, x))))));
    }
    bool application(const N& t, const N& field) const {
        return t.tag == "invoke" && t.slot == slot && t.parts.size() == 3 && t.parts[0] == field;
    }
    using Factors = std::vector<std::string>;
    void flatten(const N& term, Factors& out, const N* iterate = nullptr) const {
        if (term == unit)
            return;
        if (application(term, operation)) {
            flatten(term.parts[1], out, iterate);
            flatten(term.parts[2], out, iterate);
        } else if (iterate) {
            // At successor every leaf contributes the previous value
            // and its own fixed operand. Only the latter is flattened.
            const auto n = context.size() - 1;
            require(application(term, *iterate) && term.parts[1] == N{"ref", n} && independent(term.parts[2], n));
            flatten(term.parts[2], out);
        } else {
            auto key = encode_schema(term);
            require(!key.empty() && out.size() < kNodes);
            out.push_back(std::move(key));
        }
    }
    static void permutation(Factors& a, Factors& b) {
        std::ranges::sort(a);
        std::ranges::sort(b);
        require(a == b);
    }
    N insert(const N& hint, Factors& out) const {
        require(hint.tag == "insert" && hint.parts.empty() && hint.slot < premises.size());
        const auto& eq = premises[hint.slot];
        require(eq.tag == "eq" && eq.parts[1] == unit);
        flatten(eq.parts[0], out);
        return eq;
    }
    N check(const N& goal, const N& action) const {
        require(goal.tag == "eq" && infer_type(goal.parts[0], context) == type && type.tag == "rigid");
        auto neutral = identity();
        auto reorder = associative();
        Factors a, b;
        if (action.tag == "balance") {
            require(!action.slot && action.parts.size() == 2);
            flatten(goal.parts[0], a);
            flatten(goal.parts[1], b);
            auto first = insert(action.parts[0], a);
            auto second = insert(action.parts[1], b);
            permutation(a, b);
            return and_also(and_also(neutral, reorder), and_also(first, second));
        }
        require(action.tag == "iterate" && action.parts.empty() && context.back() == N{"natural"});
        for (const auto& p : premises)
            require(independent(p, context.size() - 1));
        const N field{"field_at", action.slot};
        const auto apply = [&](const N& n, const N& v) {
            return N{"invoke", slot, {field, n, v}};
        };
        auto base = required(all(type, equal(apply(N{"nat_lit"}, x), unit)));
        const N successor{"add", 0, {x, N{"nat_lit", 1}}};
        auto step = required(all(N{"natural"}, all(type, equal(apply(successor, y), op(apply(x, y), y)))));
        flatten(goal.parts[0], a, &field);
        flatten(goal.parts[1], b, &field);
        permutation(a, b);
        // All six equations are unconditional subgoals. The predecessor
        // hypothesis stays local to the induction in product_iteration.
        return and_also(and_also(neutral, reorder), and_also(base, step));
    }
};
} // namespace

SchemaNode product_goal(const Telescope& context, const Telescope& premises, const N& goal, const N& edge) {
    require(edge.tag == "factors" && edge.slot < context.size() && edge.parts.size() == 3);
    const auto& dict = context[edge.slot];
    require(dict.tag == "dict");
    const auto field = [&](std::size_t position, std::string_view kind) {
        const auto& hint = edge.parts[position];
        require(hint.tag == kind && hint.parts.empty() && hint.slot < dict.parts.size() - 2);
        return N{"field_at", hint.slot};
    };
    const N unit{"member", edge.slot, {field(1, "neutral")}};
    const Product p{context, premises, edge.slot, field(0, "operation"), unit, infer_type(unit, context)};
    return p.check(goal, edge.parts[2]);
}
} // namespace cppl::artifact::detail
