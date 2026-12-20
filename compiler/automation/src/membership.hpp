#pragma once

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <variant>

namespace cppl::automation {

// SPEC: CXXTYPE-006, EQ-007. A boolean observation is identified by the
// entire lookup term, including both the table and the key.
[[nodiscard]] inline bool is_boolean_lookup(const kernel::Term& term) {
    const auto* element = std::get_if<kernel::Element>(&term.node);
    if (!element || element->arguments.size() != 2)
        return false;
    const auto* lookup = std::get_if<kernel::ValueType>(&element->domain.node);
    return lookup && lookup->identity == "cppl:math:lookup" && lookup->projections.size() == 2 &&
           lookup->projections[1] == kernel::Type{kernel::kBoolean};
}

} // namespace cppl::automation
