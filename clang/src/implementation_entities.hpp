#pragma once

#include <clang-c/Index.h>

namespace cppl::clangbridge::detail {

// Whether `declaration` is the C++ implementation's own, its standard library's
// or its compiler's, by the rule implementation_entities.cpp states: what a unit
// takes to mean what the C++ standard says, and holds to no rule of its own. A
// declaration that is not known to be, one of a third party's header with it, is
// held to the rules the program's are, a system header's as any other.
bool implementation_entity(CXCursor declaration);

} // namespace cppl::clangbridge::detail
