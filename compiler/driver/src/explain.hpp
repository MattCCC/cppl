#pragma once

// What `cppl prove` and `cppl explain` print, and what they print it from: an
// obligation's verdict and goal in words, read after the kernel decided
// (docs/DEVELOPER_GUIDE.md, "The cppl command"). Nothing here decides
// anything, and nothing reads it back.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/buffer_compile.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <ostream>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// Fills what `cppl explain` reads of a record from the obligation it records:
// its identity, the goal taken apart into its leading quantifiers, the premises
// beneath them and the conclusion they are stated for, the obligation's own
// explanation, the same goal as its author would write it, and the
// counterexample verification found, if any.
void describe_goal(const obligations::Program& program, const obligations::ObligationResult& result,
                   ObligationRecord& record);

[[nodiscard]] bool print_json(const std::vector<ObligationRecord>& records, const diagnostics::Engine& engine,
                              const Options& options, std::ostream& out);

// `cppl prove`: one line per obligation, in the order verified, with its status,
// what it is, its identity and how it was decided, then a count of each status.
void print_proof_status(const std::vector<ObligationRecord>& records, std::ostream& out);

// `cppl explain`: each obligation that is not proven, or the one `selected`
// names whatever its status, taken apart. False when `selected` names one this
// command did not verify.
[[nodiscard]] bool print_explanations(const std::vector<ObligationRecord>& records, const std::string& selected,
                                      std::ostream& out);

} // namespace cppl::driver::detail
