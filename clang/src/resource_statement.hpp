#pragma once

#include "cppl/clang/ast.hpp"
#include "lowering.hpp"

#include <clang-c/Index.h>
#include <string_view>
#include <vector>

namespace cppl::clangbridge::detail {

// Under the memory safety profile, the verified definition `definition` of
// `function` lowered to its modeled program (SPEC.md MEM-047), or why it has
// none, and the resource clauses `stated`, the capabilities its contract
// states as the body's lowering reads them, recorded for the driver to derive
// its summary from (MEM-059). `stated` is null where the contract states none.
void lower_stated_resources(Function& function, CXCursor definition, std::string_view prefix,
                            const std::vector<StatedCapability>* stated);

} // namespace cppl::clangbridge::detail
