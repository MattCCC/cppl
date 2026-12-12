#pragma once

#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <string>
#include <vector>

// Objective-C in checked code, refused by name (objective_c.cpp, where each
// refusal is documented).
namespace cppl::clangbridge::detail {

// The Objective-C that `functions`, each a verified declaration or a generated
// clause or proof declaration of one, use anywhere in their signature or body,
// an unsafe block of theirs included: a message send, an Objective-C
// statement, literal or block, or a declaration, expression or type that is or
// holds an Objective-C object, class, selector or block, the first in each
// function in source order, refused where it stands (RFC 0032 CLI-012,
// CLI-016, CLI-017, CLI-018). A clause probe of a defined verified function,
// named in `clause_probes`, restates that function's parameters and states its
// result as one more, so they are refused once, at the function, and only the
// clause is looked at in the probe.
[[nodiscard]] std::vector<Diagnostic> objective_c_refusals(const std::vector<CXCursor>& functions,
                                                           const std::vector<std::string>& clause_probes);

} // namespace cppl::clangbridge::detail
