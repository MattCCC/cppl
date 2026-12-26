#pragma once

#include "cppl/driver/options.hpp"

#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// Each source unit of a link must agree on code the linker can coalesce.
// The runtime inputs, in Options::inputs order, have already been preprocessed.
[[nodiscard]] std::optional<std::string> shared_definition_problem(const Options& options,
                                                                   const std::vector<std::string>& programs,
                                                                   const std::filesystem::path& scratch,
                                                                   std::string_view target);

} // namespace cppl::driver::detail
