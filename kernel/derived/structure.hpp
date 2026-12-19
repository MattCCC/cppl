#pragma once

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <span>
#include <variant>

namespace cppl::kernel::structure {

// Count each copied node, including embedded signatures and nominal names.
// Always debit before descending, copying or multiplying a cost.
inline bool debit(std::size_t cost, std::size_t& remaining) {
    if (cost > remaining)
        return false;
    remaining -= cost;
    return true;
}

inline bool charge(const Type& type, std::size_t& remaining, unsigned depth = 0) {
    if (depth > 64 || !debit(1, remaining))
        return false;
    std::span<const Type> children;
    if (const auto* value = std::get_if<ValueType>(&type.node)) {
        if (!debit(value->identity.size(), remaining))
            return false;
        children = value->projections;
    } else if (const auto* indexed = std::get_if<IndexedType>(&type.node))
        children = indexed->element;
    for (const auto& child : children)
        if (!charge(child, remaining, depth + 1))
            return false;
    return true;
}

inline bool signature(std::span<const Type> types, std::size_t& remaining) {
    for (const auto& type : types)
        if (!charge(type, remaining))
            return false;
    return true;
}

inline bool charge(const Term& term, std::size_t& remaining, unsigned depth, unsigned limit) {
    if (depth > limit || !debit(1, remaining))
        return false;
    return std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.domain; })
                if (!charge(node.domain, remaining))
                    return false;
            if constexpr (requires { node.type.node; })
                if (!charge(node.type, remaining))
                    return false;
            if constexpr (requires { node.arguments; }) {
                for (const auto& child : node.arguments)
                    if (!charge(child, remaining, depth + 1, limit))
                        return false;
            }
            return true;
        },
        term.node);
}

} // namespace cppl::kernel::structure
