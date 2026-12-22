#pragma once

#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <expected>
#include <string>

// What the certificate producer states at a call (SPEC.md MEM-019, MEM-058):
// the summary the call names and its instantiation from what the caller
// holds. The checker derives everything again; this only proposes.
namespace cppl::obligations::detail {

// The summary of the callee `call` names: the contract of a function of
// `document` under the callee's identity, or an import; none where neither is.
[[nodiscard]] const resource::Summary* callee_summary(const resource::Certificate& document,
                                                      const resource::Function& function, const resource::Call& call);

// How many versions a summary's states name, and so how many a call may give
// contents only an outcome holds: `call_instantiation` numbers them from a
// run of the function's versions that no operation establishes and the
// caller does not hold at the call (MEM-058).
[[nodiscard]] std::uint32_t summary_versions(const resource::Summary& summary);

// The instantiation of `call`'s callee from `state`, the caller's at the
// call: regions, generations, ghosts and versions bound from what it holds,
// and its fresh regions and outcome versions numbered from ones `function`
// has and mentions nowhere else (`instantiate_call`).
[[nodiscard]] std::expected<resource::Instantiation, std::string> call_instantiation(
    const resource::Certificate& document, const resource::Function& function, const resource::Call& call,
    const resource::ResourceState& state);

} // namespace cppl::obligations::detail
