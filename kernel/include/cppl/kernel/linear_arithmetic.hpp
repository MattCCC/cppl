#pragma once

#include "cppl/kernel/types.hpp"

namespace cppl::kernel::detail {

[[nodiscard]] bool add(Wide& into, Wide value);
[[nodiscard]] bool multiply(Wide lhs, Wide rhs, Wide& out);

} // namespace cppl::kernel::detail
