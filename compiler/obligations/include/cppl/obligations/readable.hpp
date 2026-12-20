#pragma once

// A goal as its author would write it. The kernel's own description of a goal
// is exact and is what a diagnostic calls the goal; this says the same in C++
// and contract syntax, with the names the source gives. Description only: it
// is never part of an obligation's identity, and nothing reads it back.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

namespace cppl::obligations {

// Renderer only. Keep the structure of a core description, labelling
// projected collection carriers by source family and identity digest.
[[nodiscard]] std::string display_collections(std::string text);

// What C++ writes before and after a value to observe one part of it: nothing
// and `.x` for a member, `std::get<0>(` and `)` for a tuple's element.
struct Observation {
    std::string before;
    std::string after;
};

// The observations of each C++ representation a unit's goals range over, by its
// identity and in the order of its projections.
using Observations = std::map<std::string, std::vector<Observation>>;

// The name of a goal's quantifier at `position`, outermost first: the one the
// obligation knows, or `binder 3` where it knows none.
[[nodiscard]] std::string binder_name(const std::vector<std::string>& names, std::size_t position);

// The part of `value` at `index`, where `domain` is the value's type.
[[nodiscard]] std::string observed(const Observations& observations, const std::string& value,
                                   const kernel::Type& domain, std::uint64_t index);

// A goal taken apart beneath its leading quantifiers: what it supposes, each
// conjunct apart, and what it claims under that.
struct ReadableGoal {
    std::vector<std::string> assumptions;
    std::string claim;
    std::vector<diagnostics::GoalBinder> binders = {};
};

[[nodiscard]] ReadableGoal readable(const kernel::Context& context, const kernel::Proposition& goal,
                                    const std::vector<std::string>& names, const Observations& observations);

// One proposition in the same words, whole, where `names` are the values in
// scope, outermost first.
[[nodiscard]] std::string readable_under(const kernel::Context& context, const kernel::Proposition& proposition,
                                         const std::vector<std::string>& names, const Observations& observations);

} // namespace cppl::obligations
