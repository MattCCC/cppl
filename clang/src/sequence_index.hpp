#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"

#include <variant>

namespace cppl::clangbridge::detail {

// STDMODEL-012, STDMODEL-030. Preserve the actual receiver version
// when a subscript evaluates size() or the unsigned size() - 1.
// Everything else, including a call computing the offset, must keep
// the ordinary evaluation step and its obligations.
inline const Expr* indexed_length(const Expr& index) {
    const auto* difference = std::get_if<Binary>(&index.node);
    if (difference) {
        if (difference->op != BinaryOp::Sub || difference->operands.size() != 2 || index.type.kind != TypeKind::Int ||
            index.type.is_signed)
            return nullptr;
        const auto& amount = difference->operands.back();
        const auto* conversion = std::get_if<Conversion>(&amount.node);
        if (conversion && (conversion->written || conversion->operands.size() != 1))
            return nullptr;
        const auto& literal = conversion ? conversion->operands.front() : amount;
        const auto* one = std::get_if<IntLiteral>(&literal.node);
        if (!one || one->value != 1 || literal.type.kind != TypeKind::Int || amount.type.kind != TypeKind::Int ||
            amount.type.is_signed || amount.type.width != index.type.width || !amount.type.refinements.empty())
            return nullptr;
    }
    const auto& length = difference ? difference->operands.front() : index;
    const auto* projected = std::get_if<Projection>(&length.node);
    if (!projected || projected->index != 0 || projected->operands.size() != 1 || length.type.kind != TypeKind::Int ||
        length.type.is_signed || length.type.width != index.type.width)
        return nullptr;
    const auto& receiver = projected->operands.front();
    if (!source::is_sequence(receiver.type.representation.kind) ||
        !(std::holds_alternative<PlaceRef>(receiver.node) || std::holds_alternative<ParameterRef>(receiver.node)))
        return nullptr;
    return &length;
}

} // namespace cppl::clangbridge::detail
