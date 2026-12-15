#pragma once

#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"

#include <string>
#include <variant>

namespace cppl::obligations::detail {

inline kernel::Wide least(const vir::IntType& type) {
    return type.is_signed ? -(kernel::Wide{1} << (type.width - 1)) : kernel::Wide{0};
}

inline kernel::Wide greatest(const vir::IntType& type) {
    return type.is_signed ? (kernel::Wide{1} << (type.width - 1)) - 1 : (kernel::Wide{1} << type.width) - 1;
}

// The operation as written, without the parentheses a binary operation's
// description wraps itself in.
inline std::string written(const vir::Expr& expression) {
    std::string text = vir::describe(expression);
    if (std::holds_alternative<vir::Binary>(expression.node) && text.size() >= 2 && text.front() == '(' &&
        text.back() == ')') {
        text = text.substr(1, text.size() - 2);
    }
    return text;
}

} // namespace cppl::obligations::detail
