#pragma once

// A command that compiles units and links them in one step, relying on the
// verification interfaces it imports (SPEC.md BIND-004 to BIND-008). Clang
// compiles such a command's sources to temporary objects nothing else sees, so
// cppl has Clang compile each to an object of its own, validates the link of
// those objects and of the command's other inputs as it does any link it
// drives, and only then has the native toolchain link exactly what it checked.
//
// This header is a private implementation detail of cppl_driver.

#include "arguments.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"

#include <cstddef>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// Whether this command compiles units, links what it compiles, and imports
// interfaces, so its link is one cppl validates.
[[nodiscard]] bool links_in_one_step(const Options& options);

// Why a command that links in one step cannot be run as a compile of each
// source and a validated link of the objects: it reads arguments cppl does not
// see, asks for a file beside an object it does not keep, or would keep an
// object where another file of the command is. Nothing when
// it can.
[[nodiscard]] std::optional<std::string> one_step_problem(const Options& options);

// Compiles every source of a command that links in one step, each verified
// unit's from its runtime program (`replacements`, `overlay` and `target`, as
// `compile_arguments` takes them), to an object in `scratch`; validates the
// link of the objects and the command's other inputs, against the records the
// claims of each unit rest on, which `relies` holds by the unit's place in
// Options::arguments; and links them. What validation established is recorded
// in `summary`, and the trust report the command asked for is printed then.
// Returns the command's exit status: nothing is linked when a source does not
// compile or validation fails.
[[nodiscard]] int run_one_step_link(const Options& options, const RuntimePrograms& replacements,
                                    const std::vector<std::string>& programs, const std::string& overlay,
                                    std::string_view target,
                                    const std::map<std::size_t, std::vector<artifact::Dependency>>& relies,
                                    const std::filesystem::path& scratch, TrustSummary& summary);

} // namespace cppl::driver::detail
