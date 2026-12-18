#pragma once

#include "cppl/obligations/obligation.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "pipeline.hpp"

#include <optional>
#include <string>
#include <string_view>

namespace cppl::driver::detail {

resource::models::LibraryMacros library_definitions(std::string_view dump);
std::optional<std::string> bind_library_specification(const PipelineRequest& request, obligations::Program& program);

} // namespace cppl::driver::detail
