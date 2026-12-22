// The contents of a version (SPEC.md MEM-062): which versions a logical
// variable names, and what the rules owe and derive of them. A version that
// names none is unknown contents, as every version was before.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kContents = "MEM-062";

bool holds_named(const FunctionFacts& facts, const ResourceState& state) {
    const auto named = [&](const Chunk& chunk) {
        return contents_of(facts, chunk.version).has_value();
    };
    return std::any_of(state.chunks.begin(), state.chunks.end(), named) ||
           std::any_of(state.guarded.begin(), state.guarded.end(),
                       [&](const Guarded& guarded) {
                           return std::any_of(guarded.chunks.begin(), guarded.chunks.end(), named);
                       }) ||
           std::any_of(state.stored.begin(), state.stored.end(),
                       [&](const Stored& stored) { return named(stored.holder); });
}

} // namespace

Checked<void> name_contents(const Function& function, FunctionFacts& facts) {
    facts.contents.assign(function.versions, std::nullopt);
    facts.naming.assign(function.logical.size(), false);
    if (function.contents.size() > function.versions) {
        return refuse(kContents, "function " + function.contract.symbol + " names more contents than versions");
    }
    for (const Contents& named : function.contents) {
        if (named.version.value >= function.versions || named.value.value >= function.logical.size() ||
            named.value.value < facts.parameters || facts.contents[named.version.value] ||
            facts.naming[named.value.value]) {
            return refuse(kContents, "function " + function.contract.symbol +
                                         " names a version's contents by a parameter, a variable it does not have, "
                                         "or twice");
        }
        facts.contents[named.version.value] = named.value;
        facts.naming[named.value.value] = true;
    }
    if (function.contents.empty()) {
        return {};
    }
    const Summary& contract = function.contract;
    bool stated = holds_named(facts, contract.pre) || holds_named(facts, contract.normal.state) ||
                  (contract.exceptional && holds_named(facts, contract.exceptional->state));
    for (const Node& node : function.nodes) {
        const auto* assume = std::get_if<Assume>(&node.operation);
        stated = stated || (assume != nullptr && holds_named(facts, assume->granted));
    }
    if (stated) {
        return refuse(kContents, "function " + function.contract.symbol +
                                     "'s contract or a trusted boundary states contents a variable names");
    }
    return {};
}

std::optional<LogicalVar> contents_of(const FunctionFacts& facts, Version version) {
    if (version.value >= facts.contents.size()) {
        return std::nullopt;
    }
    return facts.contents[version.value];
}

bool names_contents(const FunctionFacts& facts, LogicalVar variable) {
    return variable.value < facts.naming.size() && facts.naming[variable.value];
}

Checked<void> assigns_contents(const FunctionFacts& facts, const ResourceState& state, LogicalVar target,
                               LogicalVar saved, bool assign) {
    if (names_contents(facts, saved) || (!assign && names_contents(facts, target))) {
        return refuse(kContents, "a value lands in, or is saved in, a variable naming a version's contents");
    }
    if (!names_contents(facts, target)) {
        return {};
    }
    for (std::uint32_t version = 0; version < facts.contents.size(); ++version) {
        if (facts.contents[version] == target && holds_version(state, Version{version})) {
            return refuse(kContents, "the variable naming version " + std::to_string(version) +
                                         "'s contents is assigned while a chunk holds that version");
        }
    }
    return {};
}

std::optional<kernel::Proposition> read_contents(const FunctionFacts& facts, LogicalVar target, Version version,
                                                 std::uint32_t leaves) {
    const std::optional<LogicalVar> value = contents_of(facts, version);
    const std::vector<kernel::Type>& types = facts.function->logical;
    if (!value || leaves != 1 || target.value >= types.size() || !(types[target.value] == types[value->value])) {
        return std::nullopt;
    }
    return kernel::Proposition::equality(types[target.value], kernel::Term::variable(kernel::VarIndex{target.value}),
                                         kernel::Term::variable(kernel::VarIndex{value->value}));
}

} // namespace cppl::resource::detail
