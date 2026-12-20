#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"

#include <memory>
#include <string>

namespace cppl::driver::math {
[[nodiscard]] std::unique_ptr<const std::string> lower_general(const frontend::TokenStream& stream,
                                                               const frontend::Syntax& syntax,
                                                               diagnostics::Engine& engine);
} // namespace cppl::driver::math
