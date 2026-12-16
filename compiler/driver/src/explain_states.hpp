#pragma once

// What `cppl explain` says of the written proofs behind an obligation: the goal
// each statement was given and what it left (docs/DEVELOPER_GUIDE.md, "The cppl
// command"). A statement closes a goal only in a proof the kernel accepted;
// until then it offers evidence and no more.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/obligations/proof_states.hpp"
#include "report_json.hpp"

#include <ostream>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

void print_proof_states(const obligations::ProofTrace& proof, std::ostream& out);

// The same proofs as an array of objects, each with its states in the order its
// statements are written.
void write_proof_states(Writer& json, const std::vector<obligations::ProofTrace>& proofs);

} // namespace cppl::driver::detail
