#pragma once

#include "cppl/kernel/term.hpp"

namespace cppl::kernel::detail {

// Copy the node's metadata, never its recursively owned argument vector.
// A new child is constructed only by the caller's checked traversal.
[[nodiscard]] inline Call empty_term_node(const Call& node) {
    return Call{node.callee, {}};
}
[[nodiscard]] inline Prim empty_term_node(const Prim& node) {
    return Prim{node.op, node.type, {}};
}
[[nodiscard]] inline Projection empty_term_node(const Projection& node) {
    return Projection{node.domain, node.index, {}};
}
[[nodiscard]] inline Element empty_term_node(const Element& node) {
    return Element{node.domain, {}};
}
[[nodiscard]] inline FloatPrim empty_term_node(const FloatPrim& node) {
    return FloatPrim{node.op, node.type, {}};
}

} // namespace cppl::kernel::detail
