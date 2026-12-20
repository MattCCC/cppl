#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"

#include <memory>
#include <string>
#include <vector>

namespace cppl::driver::math {
[[nodiscard]] std::unique_ptr<const std::string> lower_general(const frontend::TokenStream& stream,
                                                               const frontend::Syntax& syntax,
                                                               diagnostics::Engine& engine,
                                                               std::vector<obligations::Obligation>& typed,
                                                               const obligations::Imports* imports);
} // namespace cppl::driver::math
