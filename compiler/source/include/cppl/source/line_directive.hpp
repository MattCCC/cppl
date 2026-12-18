#pragma once

#include <cstdint>
#include <string>
#include <string_view>

namespace cppl::source {

// Restore a presumed location after inserted text. A filename
// always occupies one string token, even when it contains newlines.
// Returns no directive for an absent location.
[[nodiscard]] std::string line_directive(std::uint32_t line, std::string_view file);

} // namespace cppl::source
