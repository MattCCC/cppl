#pragma once

#include "cppl/driver/options.hpp"

#include <string_view>

namespace cppl::driver::detail {

// What `cppl --help` prints, or `cppl <command> --help` for a command.
// `Command::Build` gives the overview: `cppl build` is `cppl`.
[[nodiscard]] std::string_view help_text(Command command);

} // namespace cppl::driver::detail
