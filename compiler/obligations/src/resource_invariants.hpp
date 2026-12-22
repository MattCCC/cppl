#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

// The facts a producer proposes for the context where routes meet (SPEC.md
// MEM-061): annotation inference by candidate elimination. A meet's
// variables are those naming the contents of its join versions; the
// candidates are the bounds and equalities its routes give them, made
// one-sided, the bound its loop's condition tests, made non-strict, and the
// order and equality of two of them. The producer keeps a candidate only
// where every route entails it, and drops it, and makes its proof again,
// where a later route does not, so what it keeps at a loop's head is an
// invariant of the loop. Nothing here is trusted: every fact kept is owed by
// each edge that does not hold it as it is, and proven by the kernel.
namespace cppl::obligations::detail {

// The most candidates proposed for one meet.
inline constexpr std::size_t kMaxCandidates = 48;

// The variables naming the contents of the join versions of the chunks
// `planned` at a meet: versions no `Write`, `Begin` or `End` of `function`
// establishes, of a machine integer type.
[[nodiscard]] std::vector<resource::LogicalVar> meet_variables(const resource::Function& function,
                                                               std::span<const PlannedChunk> planned);

// The candidates for the context of meet `node` of `function`, whose
// variables are `variables`, from the contexts `arrivals` its routes bring,
// without the facts those contexts hold already. At most kMaxCandidates, in
// a fixed order.
[[nodiscard]] std::vector<kernel::Proposition> invariant_candidates(
    const resource::Function& function, std::uint32_t node, std::span<const resource::LogicalVar> variables,
    std::span<const std::vector<kernel::Proposition>* const> arrivals);

} // namespace cppl::obligations::detail
