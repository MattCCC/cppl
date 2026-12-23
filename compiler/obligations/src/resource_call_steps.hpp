#pragma once

#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <expected>
#include <span>
#include <string>
#include <vector>

// What the certificate producer states at a call (SPEC.md MEM-019, MEM-058,
// MEM-059): the summary the call names, its instantiation from what the
// caller holds, the ghost steps that bring what the caller holds to what the
// callee takes and back, and those that bring a function with pointer
// parameters to its outcome at an exit. The checker derives everything
// again; this only proposes.
namespace cppl::obligations::detail {

// The summary of the callee `call` names: the contract of a function of
// `document` under the callee's identity, or an import; none where neither is.
[[nodiscard]] const resource::Summary* callee_summary(const resource::Certificate& document,
                                                      const resource::Function& function, const resource::Call& call);

// How many versions a summary's states name, and so how many a call may give
// contents only an outcome holds: `call_instantiation` numbers them from a
// run of the function's versions that no operation establishes and the
// caller does not hold at the call (MEM-058), which the lowering reserves at
// a call passing pointers (MEM-059).
[[nodiscard]] std::uint32_t summary_versions(const resource::Summary& summary);

// The instantiation of `call`'s callee from `state`, the caller's at the
// call: regions, generations, ghosts and versions bound from what it holds,
// and its fresh regions and outcome versions numbered from ones `function`
// has and mentions nowhere else (`instantiate_call`). Where the caller does
// not hold what the summary needs, an instantiation the checker refuses, so
// that the refusal is the checker's (MEM-059).
[[nodiscard]] std::expected<resource::Instantiation, std::string> call_instantiation(
    const resource::Certificate& document, const resource::Function& function, const resource::Call& call,
    const resource::ResourceState& state);

// The steps on an edge into `call` that bring `state` to what its callee
// takes of each object passed: a share split off the whole of an initialized
// object for `readable`, the contents of a whole initialized one forgotten
// for `writable`. Nothing where the caller holds neither (MEM-059).
[[nodiscard]] std::vector<resource::GhostStep> call_preparation(const resource::Certificate& document,
                                                                const resource::Function& function,
                                                                const resource::Call& call,
                                                                const resource::NodeState& state);

// The steps on an edge out of a call that join the shares of one footprint,
// state and version the caller kept and the callee gave back, and the ranges
// a preparation split, at the version `planned` gives where they differ
// (MEM-059).
[[nodiscard]] std::vector<resource::GhostStep> call_joins(const resource::Function& function,
                                                          const resource::NodeState& state,
                                                          std::span<const PlannedChunk> planned);

// Whether node `node` is an exit whose input the plan gives: an exit of a
// function whose contract designates regions of its caller (MEM-059).
[[nodiscard]] bool settles_at(const resource::Function& function, std::uint32_t node);

// The steps on an edge into an exit that give up what `state` holds of the
// regions the contract designates and `planned`, the exit's plan, does not
// list, guarded resources among them, and that halve an object held at more
// than the share the exit's outcome gives back down to that share, giving up
// each other half (MEM-059).
[[nodiscard]] std::vector<resource::GhostStep> exit_drops(const resource::Function& function, std::uint32_t target,
                                                          std::span<const PlannedChunk> planned,
                                                          const resource::ResourceState& state);

} // namespace cppl::obligations::detail
