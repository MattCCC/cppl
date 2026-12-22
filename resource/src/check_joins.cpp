// Contents a variable names where routes meet (SPEC.md MEM-061, MEM-062): a
// meet's or a loop head's join version may be named like a write's. Each
// route arrives with its own version's contents named and revises its chunk
// to the join, owing that the join's variable equals its own; the program
// assigns the join's variable on that route only while no chunk holds the join
// version (`assigns_contents`), so on every route the variable is the value
// the chunk holds once it arrives.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/state.hpp"

#include <optional>
#include <string_view>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kContents = "MEM-062";

} // namespace

Checked<kernel::Proposition> revised_contents(const FunctionFacts& facts, const ResourceState& state,
                                              const Chunk& chunk, Version version) {
    const std::optional<LogicalVar> joined = contents_of(facts, version);
    const std::optional<LogicalVar> arriving = contents_of(facts, chunk.version);
    if (!joined || version.value >= facts.function->versions || established(facts, version)) {
        return refuse(kContents, "a chunk is revised to a version a write, beginning or end establishes");
    }
    if (holds_version(state, version)) {
        return refuse(kContents, "a chunk is revised to named contents another chunk holds");
    }
    const auto& types = facts.function->logical;
    if (!arriving || !(types[arriving->value] == types[joined->value])) {
        return refuse(kContents, "a chunk whose contents no variable of the join's type names is revised to "
                                 "named contents");
    }
    return kernel::Proposition::equality(types[joined->value], kernel::Term::variable(kernel::VarIndex{joined->value}),
                                         kernel::Term::variable(kernel::VarIndex{arriving->value}));
}

} // namespace cppl::resource::detail
