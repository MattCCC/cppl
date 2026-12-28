#pragma once

// What `cppl prove` and `cppl explain` print, and what they print it from: an
// obligation's verdict and goal in words, read after the kernel decided
// (docs/DEVELOPER_GUIDE.md, "The cppl command"). Nothing here decides
// anything, and nothing reads it back.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <cstddef>
#include <optional>
#include <ostream>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// What a command verified, unit by unit in the order the units were given.
struct Results {
    std::vector<ObligationRecord> obligations;
    std::vector<ClaimRecord> claims;
    // Whether the obligations are the whole of what was to be verified. False
    // when a unit was refused for something that is no obligation, such as C++
    // outside the modeled fragment: a report of the rest must say so rather
    // than pass for a report of everything.
    bool complete = true;

    void add(const std::vector<ObligationRecord>& unit, const std::vector<ClaimRecord>& stated);
};

// Whether the obligations a compile recorded are the whole of what was to be
// verified, as `Results::complete` states it: no error was reported in
// `engine` that is no obligation's refusal.
[[nodiscard]] bool complete_results(const diagnostics::Engine& engine);

// The claim each obligation belongs to, as an index into `Results::claims`.
[[nodiscard]] std::vector<std::optional<std::size_t>> claim_of_each(const Results& results);

// The identity a report names `record` by: its obligation's or, for a trusted
// memory proposition, its assumption's.
[[nodiscard]] const std::string& report_identity(const ObligationRecord& record);

[[nodiscard]] bool unproven(const ObligationRecord& record);

// Fills what `cppl explain` reads of a record from the obligation it records:
// its identity, the goal taken apart into its leading quantifiers, the premises
// beneath them and the conclusion they are stated for, the obligation's own
// explanation, the same goal as its author would write it, and the
// counterexample verification found, if any.
void describe_goal(const obligations::Program& program, const obligations::ObligationResult& result,
                   ObligationRecord& record);

// What the command reports, as a JSON document: the diagnostics, every claim
// and the obligations. `cppl explain` lists only the obligations its text would
// take apart. False when it is to explain one this command did not verify.
// Defined in result_json.cpp.
[[nodiscard]] bool print_json(const Results& results, const diagnostics::Engine& engine, const Options& options,
                              std::ostream& out);

// `cppl prove`: each claim with its obligations beneath it, one line per
// obligation with its status, what it is, its identity and how it was decided,
// then a count of each status. A law or a proof is the obligation it states, so
// that line is its heading; a contract has a heading of its own.
void print_proof_status(const Results& results, std::ostream& out);

// `cppl explain`: each obligation that is not proven, or the one `selected`
// names whatever its status, taken apart. False when `selected` names one this
// command did not verify.
[[nodiscard]] bool print_explanations(const Results& results, const std::string& selected, std::ostream& out);

} // namespace cppl::driver::detail
