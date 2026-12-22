#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

// Contents where routes meet (SPEC.md MEM-061, MEM-062). Where routes meet
// with different versions of a scalar object initialized on every one of
// them, and at a loop's head, whose versions are its own, the join version's
// contents are named by a variable as a write's are. Each route assigns that
// variable the contents it arrives with, by an `Assign` that runs nothing,
// just before the meet; the certificate revises the route's chunk to the join
// version, which owes the two equal (the checker's rule). Two reads of one
// unchanged object after the meet are then equal, a fact the loop's condition
// proves of its counter reaches the body, and the loop's head can state what
// its variables hold on every iteration.
//
// A join is named only where every route's version is named, and none of an
// object live where a call is given a pointer is (`settle_contents`): the
// elements of an array, objects `new` made, objects of class type and every
// version a call may have changed stay unknown. Its `Assign`s then assign a
// variable that names nothing.
namespace cppl::clangbridge::detail {

// A scalar object initialized, whose contents a variable may name.
bool ResourceLowering::names_scalar(const Live& live) {
    return live.naming == Naming::Object && live.object.runs.empty() && !live.layout.has_value() &&
           live.object.state == resource::ObjectState::Initialized;
}

// Emits, on the ends `open_` holds, in `arriving`, the `Assign` of each named
// join's variable whose object arrives at another version than the join's.
void ResourceLowering::assign_joins(const PathState& arriving,
                                    const std::vector<std::pair<std::size_t, std::size_t>>& at, CXCursor where) {
    for (const auto& [object, join] : at) {
        if (object >= arriving.live.size()) {
            continue;
        }
        const resource::Version version = arriving.live[object].object.version;
        if (version == joined_[join].version) {
            continue;
        }
        const kernel::IntType type = joined_[join].type;
        const std::uint32_t node = emit(
            resource::Assign{resource::LogicalVar{}, kernel::Term::literal(type, 0), resource::LogicalVar{}}, where);
        joined_[join].arrivals.emplace_back(node, version);
    }
}

// After `join` met `routes`, the first of which arrived in `first`: each
// scalar object the meet gave a version no route reaching it arrives with
// gets a join, and every route assigns the join's variable.
void ResourceLowering::name_meet(std::vector<Route>& routes, const PathState& first, CXCursor at) {
    const auto arrives_with = [&](std::size_t index, resource::Version version) {
        for (std::size_t route = 0; route < routes.size(); ++route) {
            const PathState& arriving = route == 0 ? first : routes[route].state;
            if (!routes[route].ends.empty() && index < arriving.live.size() &&
                arriving.live[index].object.version == version) {
                return true;
            }
        }
        return false;
    };
    std::vector<std::pair<std::size_t, std::size_t>> joins;
    for (std::size_t index = 0; index < state_.live.size() && index < first.live.size(); ++index) {
        const Live& live = state_.live[index];
        if (!names_scalar(live) || arrives_with(index, live.object.version)) {
            continue;
        }
        joins.emplace_back(index, joined_.size());
        joined_.push_back(Joined{live.object.version, live.type, {}});
    }
    if (joins.empty()) {
        return;
    }
    const PathState met = std::move(state_);
    std::vector<OpenEnd> ends;
    for (std::size_t route = 0; route < routes.size(); ++route) {
        if (routes[route].ends.empty()) {
            continue;
        }
        state_ = route == 0 ? first : routes[route].state;
        open_ = routes[route].ends;
        assign_joins(state_, joins, at);
        ends.insert(ends.end(), open_.begin(), open_.end());
    }
    state_ = met;
    open_ = std::move(ends);
}

// A loop's head rejoined from `entry`: each scalar object initialized there
// gets its head version named, and the loop's entry assigns it first.
void ResourceLowering::name_head(const PathState& entry, CXCursor at) {
    std::vector<std::pair<std::size_t, std::size_t>> joins;
    for (std::size_t index = 0; index < state_.live.size() && index < entry.live.size(); ++index) {
        const Live& live = state_.live[index];
        if (!names_scalar(live) || live.object.version == entry.live[index].object.version) {
            continue;
        }
        joins.emplace_back(index, joined_.size());
        joined_.push_back(Joined{live.object.version, live.type, {}});
    }
    if (joins.empty()) {
        return;
    }
    PathState head = std::move(state_);
    state_ = entry;
    assign_joins(state_, joins, at);
    state_ = std::move(head);
}

// An iteration's end returning to the head lowered in `head`, in `arriving`
// on `ends`: each named head version's variable is assigned what the object
// arrives with, and `ends` become the last such `Assign`'s. Nothing else of
// the path being lowered changes.
void ResourceLowering::arrive_named(const PathState& arriving, std::vector<OpenEnd>& ends, const PathState& head,
                                    CXCursor at) {
    advance_back_edge(arriving, ends); // MEM-061
    std::vector<std::pair<std::size_t, std::size_t>> joins;
    for (std::size_t index = 0; index < head.live.size() && index < arriving.live.size(); ++index) {
        if (clang_equalCursors(head.live[index].declaration, arriving.live[index].declaration) == 0) {
            continue;
        }
        const auto join = std::ranges::find_if(
            joined_, [&](const Joined& entry) { return entry.version == head.live[index].object.version; });
        if (join != joined_.end()) {
            joins.emplace_back(index, static_cast<std::size_t>(join - joined_.begin()));
        }
    }
    if (joins.empty() || ends.empty()) {
        return;
    }
    PathState kept = state_;
    std::vector<OpenEnd> open = open_;
    state_ = arriving;
    open_ = ends;
    assign_joins(state_, joins, at);
    ends = open_;
    state_ = std::move(kept);
    if (&ends != &open_) {
        open_ = std::move(open);
    }
}

// Each join gets its variable, named where every route's version is named
// and no call given a pointer is made while an object holds it, as the
// greatest such set; each route's `Assign` then assigns it the variable of
// the version the route arrives with, or a meaningless zero where it names
// nothing.
void ResourceLowering::settle_joins(const std::vector<resource::Version>& passed) {
    const auto plain = [&](resource::Version version) {
        return std::ranges::any_of(program_.contents,
                                   [&](const resource::Contents& entry) { return entry.version == version; });
    };
    std::vector<bool> named(joined_.size(), true);
    for (std::size_t join = 0; join < joined_.size(); ++join) {
        named[join] = std::ranges::find(passed, joined_[join].version) == passed.end() && !plain(joined_[join].version);
    }
    const auto named_join = [&](resource::Version version) -> bool {
        for (std::size_t join = 0; join < joined_.size(); ++join) {
            if (joined_[join].version == version) {
                return named[join];
            }
        }
        return false;
    };
    for (bool changed = true; changed;) {
        changed = false;
        for (std::size_t join = 0; join < joined_.size(); ++join) {
            if (!named[join]) {
                continue;
            }
            for (const auto& [node, version] : joined_[join].arrivals) {
                if (!plain(version) && !named_join(version)) {
                    named[join] = false;
                    changed = true;
                    break;
                }
            }
        }
    }
    std::vector<resource::LogicalVar> variables;
    std::vector<resource::LogicalVar> unnamed;
    for (std::size_t join = 0; join < joined_.size(); ++join) {
        variables.push_back(joined_[join].variable.value_or(resource::LogicalVar{}));
        if (!joined_[join].variable.has_value()) {
            variables.back() = fresh_logical(joined_[join].type);
        }
        if (named[join]) {
            program_.contents.push_back(resource::Contents{joined_[join].version, variables.back()});
        } else {
            unnamed.push_back(variables.back());
        }
    }
    settle_advances(unnamed); // MEM-061
    const auto variable_of = [&](resource::Version version) -> std::optional<resource::LogicalVar> {
        for (const resource::Contents& entry : program_.contents) {
            if (entry.version == version) {
                return entry.value;
            }
        }
        return std::nullopt;
    };
    for (std::size_t join = 0; join < joined_.size(); ++join) {
        for (const auto& [node, version] : joined_[join].arrivals) {
            auto& assign = std::get<resource::Assign>(program_.nodes[node].operation);
            assign.target = variables[join];
            assign.saved = fresh_logical(joined_[join].type);
            const std::optional<resource::LogicalVar> arriving = named[join] ? variable_of(version) : std::nullopt;
            if (arriving.has_value()) {
                assign.value = kernel::Term::variable(kernel::VarIndex{arriving->value});
            }
        }
    }
    joined_.clear();
}

} // namespace cppl::clangbridge::detail
