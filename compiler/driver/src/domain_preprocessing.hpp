#pragma once

#include "cppl/driver/process.hpp"

#include <filesystem>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// Runs Clang's -E command, protecting domain tokens before macro expansion.
// The output file holds the restored spellings, printed as CPPL reads them,
// whatever options of the printing the command holds. The flag identifies the
// stringization-only and stream cases where even ordinary code needs that text.
[[nodiscard]] ProcessResult preprocess_domains(const std::string& clang, const std::vector<std::string>& given,
                                               const std::string& input, const std::filesystem::path& output,
                                               bool& restored);

} // namespace cppl::driver::detail
