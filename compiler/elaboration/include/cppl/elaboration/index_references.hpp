#pragma once

#include "cppl/source/refinement_index.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <variant>

namespace cppl::elaboration {

// DEP-009. Positions in a type are absolute in the same scope as
// ParameterRef. Visit just this node's types. The caller walks expression
// children, where the scope can change again (a quantifier body or old).
// A binder's own type sees only the preceding binders in its list.
template <class Expression, class Visitor>
[[nodiscard]] bool visit_index_references(Expression& expression, const Visitor& visit) {
    const auto term = [&](auto&& self, auto& index, std::size_t preceding, unsigned depth) -> bool {
        if (depth >= 128)
            return false;
        if (index.operation == source::IndexOperation::Parameter && !visit(index.parameter, preceding))
            return false;
        for (auto& child : index.operands)
            if (!self(self, child, preceding, depth + 1))
                return false;
        return true;
    };
    const auto type = [&](auto&& self, auto& value, std::size_t preceding, unsigned depth) -> bool {
        if (depth > 32)
            return false;
        for (auto& refinement : value.refinements)
            for (auto& index : refinement.bindings)
                if (!term(term, index, preceding, 0))
                    return false;
        if (auto* product = std::get_if<vir::ValueType>(&value.node))
            for (auto& child : product->projections)
                if (!self(self, child, preceding, depth + 1))
                    return false;
        return true;
    };
    if (!type(type, expression.type, 0, 0))
        return false;
    if (auto* equality = std::get_if<vir::FormalEquality>(&expression.node))
        return type(type, equality->operand_type, 0, 0);
    const auto binders = [&](auto& quantifier) {
        for (std::size_t i = 0; i < quantifier.binders.size(); ++i)
            if (!type(type, quantifier.binders[i], i, 0))
                return false;
        return true;
    };
    if (auto* universal = std::get_if<vir::Universal>(&expression.node))
        return binders(*universal);
    if (auto* existential = std::get_if<vir::Existential>(&expression.node))
        return binders(*existential);
    return true;
}

} // namespace cppl::elaboration
