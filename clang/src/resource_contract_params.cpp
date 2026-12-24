#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Pointer parameters and resource contracts (SPEC.md MEM-059).
//
// The lowering is given the summary a function's resource contract states,
// by its USR; it never computes one. A function whose summary it is given
// has its pointer parameters as the summary's pointer parameters, the
// objects their clauses state held as the summary's precondition holds them,
// and at each exit what its normal outcome states; a call passes pointers to
// a callee whose summary it is given. Whether an access or a call is defined
// is never decided here: the lowering states the operations, and the
// certificate checker refuses what the resources held do not allow.
namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kContracts = "MEM-059";

bool pointer_typed(CXCursor cursor) {
    return clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Pointer;
}

// A chunk of one object at its pointer's offset: `[lo, lo + 1)` of a scalar's
// one leaf, as an unsized clause states it, or `[0, n)` of a class object's
// `n` leaves (MEM-065).
bool one_object(const resource::Chunk& chunk, std::uint32_t leaves = 1) {
    if (leaves != 1) {
        return chunk.footprint.lo == resource::integer(0) && chunk.footprint.hi == resource::integer(leaves);
    }
    return chunk.footprint.hi == resource::plus(chunk.footprint.lo, resource::integer(1));
}

// The leaves of the object each region designated by a pointer parameter
// holds, by region: one, or a class object's (MEM-065).
std::uint32_t leaves_of(const resource::Summary& summary, resource::RegionVar region,
                        const std::vector<std::uint32_t>& leaves) {
    for (const resource::Provenance& fact : summary.pre.provenance) {
        if (fact.region == region && fact.pointer.value < leaves.size()) {
            return leaves[fact.pointer.value];
        }
    }
    return 1;
}

// The region pointer parameter `pointer` designates by the precondition, and
// whether a guard holds it.
struct Designated {
    resource::RegionVar region;
    bool guarded = false;
};

std::optional<Designated> designated_by(const resource::Summary& summary, resource::PointerVar pointer) {
    for (const resource::Provenance& fact : summary.pre.provenance) {
        if (fact.pointer == pointer) {
            return Designated{fact.region, false};
        }
    }
    for (const resource::Guarded& guarded : summary.pre.guarded) {
        if (guarded.pointer == pointer) {
            return Designated{guarded.provenance.region, true};
        }
    }
    return std::nullopt;
}

// The chunk of `region` the precondition takes, guarded or not.
const resource::Chunk* required(const resource::Summary& summary, const Designated& designated) {
    if (designated.guarded) {
        for (const resource::Guarded& guarded : summary.pre.guarded) {
            if (guarded.provenance.region == designated.region && guarded.chunks.size() == 1) {
                return &guarded.chunks.front();
            }
        }
        return nullptr;
    }
    for (const resource::Chunk& chunk : summary.pre.chunks) {
        if (chunk.footprint.region == designated.region) {
            return &chunk;
        }
    }
    return nullptr;
}

const resource::Chunk* given_back(const resource::Summary& summary, resource::RegionVar region) {
    for (const resource::Chunk& chunk : summary.normal.state.chunks) {
        if (chunk.footprint.region == region) {
            return &chunk;
        }
    }
    return nullptr;
}

// Why the lowering does not model a summary, by the form it states; none
// where it does (MEM-059).
std::optional<std::string> unmodeled(const resource::Summary& summary, const std::vector<std::uint32_t>& leaves) {
    // By-value arguments bind no logical parameter (MEM-058), so nothing may
    // be stated of them; what is stated of the pointers' ghosts the checker
    // owes at each call and the body reads from its context.
    if (!summary.logical_parameters.empty()) {
        return "an ordinary predicate or guarantee over the function's arguments";
    }
    if (summary.pointer_results != 0 || summary.fresh_regions != 0 || !summary.normal.state.provenance.empty()) {
        return "a returned pointer";
    }
    if (!summary.pre.releases.empty() || !summary.normal.state.releases.empty()) {
        return "'owns'";
    }
    if (!summary.live.empty()) {
        return "'alive' or 'aliases'";
    }
    if (summary.exceptional.has_value()) {
        return "an exceptional outcome";
    }
    if (!summary.normal.state.guarded.empty()) {
        return "a guarded capability in a postcondition";
    }
    const auto sized = [&](const resource::Chunk& chunk) {
        return !one_object(chunk, leaves_of(summary, chunk.footprint.region, leaves));
    };
    bool any_sized =
        std::ranges::any_of(summary.pre.chunks, sized) || std::ranges::any_of(summary.normal.state.chunks, sized);
    for (const resource::Guarded& guarded : summary.pre.guarded) {
        any_sized = any_sized || guarded.chunks.size() != 1 || std::ranges::any_of(guarded.chunks, sized) ||
                    !guarded.releases.empty() ||
                    (guarded.pointer.value < leaves.size() && leaves[guarded.pointer.value] != 1);
    }
    if (any_sized) {
        return "a sized 'readable' or 'writable'";
    }
    return std::nullopt;
}

} // namespace

std::uint32_t resource_summary_versions(const resource::Summary& summary) {
    std::uint32_t count = 0;
    const auto note = [&](const resource::ResourceState& state) {
        for (const resource::Chunk& chunk : state.chunks) {
            count = std::max(count, chunk.version.value + 1);
        }
        for (const resource::Guarded& guarded : state.guarded) {
            for (const resource::Chunk& chunk : guarded.chunks) {
                count = std::max(count, chunk.version.value + 1);
            }
        }
    };
    note(summary.pre);
    note(summary.normal.state);
    if (summary.exceptional.has_value()) {
        note(summary.exceptional->state);
    }
    return count;
}

std::expected<ResourceProgram, ResourceRefusal> lower_contracted_resource_program(CXCursor definition,
                                                                                  std::string_view symbol,
                                                                                  std::string_view prefix,
                                                                                  const ResourceSummaries& summaries) {
    ResourceLowering lowering(symbol, prefix);
    lowering.use_summaries(&summaries);
    return lowering.lower(definition);
}

void ResourceLowering::use_summaries(const ResourceSummaries* summaries) {
    summaries_ = summaries;
}

const resource::Summary* ResourceLowering::summary_of(std::string_view symbol) const {
    if (summaries_ == nullptr) {
        return nullptr;
    }
    const auto found = summaries_->find(symbol);
    return found == summaries_->end() ? nullptr : &found->second;
}

// The pointer parameters of a function whose summary is given: pointer
// variables 0 to m-1, in order, each designating the region its provenance
// names, and the object a clause states held as the precondition holds it,
// under its guard where the clause is guarded. Its ghost parameters are its
// first logical variables, and its regions and versions begin past the
// summary's (MEM-019, MEM-059).
ResourceLowering::Done ResourceLowering::lower_contract_parameters(CXCursor definition) {
    std::vector<CXCursor> pointers;
    const int count = clang_Cursor_getNumArguments(definition);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        if (pointer_typed(parameter)) {
            pointers.push_back(parameter);
        }
    }
    const resource::Summary* summary = summary_of(symbol_);
    if (pointers.empty() || summary == nullptr) {
        return {};
    }
    // A pointer to an object of a class MEM-066 or MEM-067 lays out
    // designates its leaves (MEM-065); any other pointee is one leaf.
    std::vector<std::uint32_t> leaves;
    std::vector<std::optional<std::size_t>> layouts;
    for (const CXCursor parameter : pointers) {
        const CXType pointee = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter)));
        std::optional<std::size_t> layout;
        if (!resource_scalar(pointee) && resource_names_class(pointee)) {
            auto laid = class_layout(pointee);
            if (!laid) {
                return std::unexpected(resource_refusal(parameter, class_rule_,
                                                        "parameter '" + take(clang_getCursorSpelling(parameter)) +
                                                            "' is a pointer to " + laid.error()));
            }
            layout = *laid;
        }
        leaves.push_back(layout.has_value() ? classes_[*layout].leaves : 1);
        layouts.push_back(layout);
    }
    if (const auto refused = unmodeled(*summary, leaves)) {
        return std::unexpected(resource_refusal(definition, std::string(kContracts),
                                                "a resource contract stating " + *refused +
                                                    " is not modeled by the resource program yet"));
    }
    if (summary->symbol != symbol_ || summary->origin != resource::SummaryOrigin::Checked ||
        summary->pointer_parameters != pointers.size() ||
        !(summary->logical_results == program_.contract.logical_results) || program_.pointers != 0 ||
        program_.regions != 0 || program_.versions != 0 || !program_.logical.empty()) {
        return std::unexpected(resource_refusal(definition, std::string(kCorrespondence),
                                                "the resource contract given is not this function's"));
    }
    for (const kernel::Type& ghost : summary->ghost_parameters) {
        program_.logical.push_back(ghost);
    }
    program_.pointers = summary->pointer_parameters;
    program_.regions = summary->regions;
    program_.versions = resource_summary_versions(*summary);
    program_.contract = *summary;
    own_ = summary;
    for (std::uint32_t index = 0; index < pointers.size(); ++index) {
        const CXCursor parameter = pointers[index];
        const std::string name = take(clang_getCursorSpelling(parameter));
        const auto pointee =
            resource_scalar(clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter))));
        if (!pointee && !layouts[index].has_value()) {
            return std::unexpected(resource_refusal(parameter, std::string(kContracts),
                                                    "parameter '" + name + "' is a pointer to " + pointee.error() +
                                                        ", which the resource program does not model yet"));
        }
        const resource::PointerVar pointer{index};
        Live alias;
        alias.declaration = parameter;
        alias.type = pointee.value_or(kernel::IntType{});
        alias.layout = layouts[index];
        alias.naming = Naming::Pointer;
        alias.object.name = name;
        alias.alias = pointer;
        const std::optional<Designated> designated = designated_by(*summary, pointer);
        if (designated.has_value()) {
            alias.designates = designated->region;
        }
        state_.live.push_back(alias);
        if (!designated.has_value()) {
            continue;
        }
        const resource::Chunk* held = required(*summary, *designated);
        if (held == nullptr) {
            continue;
        }
        Live object;
        object.type = pointee.value_or(kernel::IntType{});
        object.layout = layouts[index];
        object.storage = resource::StorageKind::Caller;
        object.object.name = "*" + name;
        object.object.storage = pointer;
        object.object.pointer = pointer;
        object.object.region = held->footprint.region;
        object.object.state = held->state;
        object.object.version = held->version;
        if (layouts[index].has_value()) {
            object.object.leaves = leaves[index];
            object.object.runs = {LiveRun{0, leaves[index], held->state, held->version}};
        }
        if (designated->guarded) {
            object.guard = pointer;
        }
        state_.unscoped.push_back(std::move(object));
    }
    return {};
}

// A function with resource clauses that can exit by an exception would leave
// by an outcome its summary does not state (MEM-059).
ResourceLowering::Done ResourceLowering::check_contract_exits(CXCursor definition) const {
    if (own_ != nullptr && program_.contract.exceptional.has_value()) {
        return std::unexpected(resource_refusal(definition, std::string(kContracts),
                                                "a function with resource clauses that can exit by an exception is "
                                                "not modeled by the resource program yet"));
    }
    return {};
}

// Before a `Return`: what the normal outcome gives back of an object a
// parameter designates is held at the state and version it states; the rest
// is given up, and the certificate drops it on the edge into the exit.
void ResourceLowering::settle_contract() {
    if (own_ == nullptr) {
        return;
    }
    std::erase_if(state_.unscoped, [&](Live& object) {
        if (object.storage != resource::StorageKind::Caller) {
            return false;
        }
        const resource::Chunk* back = given_back(*own_, object.object.region);
        if (back == nullptr) {
            return true;
        }
        object.object.state = back->state;
        object.object.version = back->version;
        if (!object.object.runs.empty()) {
            object.object.runs = {LiveRun{0, object.object.leaves, back->state, back->version}};
        }
        return false;
    });
}

// A pointer argument of a callee whose summary is given: `&` of an object, a
// local pointer or a pointer parameter, or `nullptr`, which is passed as a
// pointer variable `Null` sets (MEM-059). Any other form is refused where
// `pointer_value` refuses it.
ResourceLowering::Lowered<ResourceLowering::Passed> ResourceLowering::pointer_argument(CXCursor argument,
                                                                                       CXCursor parameter) {
    const auto pointee = resource_scalar(clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter))));
    if (!pointee) {
        return std::unexpected(resource_refusal(argument, std::string(kContracts),
                                                "a pointer argument to " + pointee.error() +
                                                    " is not modeled by the resource program yet"));
    }
    auto value = pointer_value(argument, 0);
    if (!value) {
        return std::unexpected(std::move(value.error()));
    }
    if (!(value->type == *pointee)) {
        return std::unexpected(resource_refusal(argument, std::string(kCorrespondence),
                                                "a pointer argument of this call is not of its parameter's type"));
    }
    if (!value->pointer.has_value()) {
        const resource::PointerVar null{program_.pointers++};
        emit(resource::Null{null}, argument);
        return Passed{null, std::nullopt};
    }
    if (value->element.has_value()) {
        return std::unexpected(resource_refusal(argument, std::string(kContracts),
                                                "a pointer to an element of an array passed to a pointer parameter "
                                                "is not modeled by the resource program yet"));
    }
    if (value->region.has_value()) {
        const Place place = place_through(*value->pointer, value->region, value->type);
        if (place.object != nullptr && !place.object->object.runs.empty()) {
            return std::unexpected(resource_refusal(argument, std::string(kContracts),
                                                    "an array passed to a pointer parameter is not modeled by the "
                                                    "resource program yet"));
        }
    }
    return Passed{*value->pointer, value->region};
}

// After a call: an object passed to a parameter whose clause the callee's
// outcome restates holds what it gives back, a share's contents unchanged
// and a writable object's indeterminate, at a version of its own; what the
// outcome does not give back the lowering leaves as it was, and the checker
// refuses what the caller does with it next (MEM-059).
void ResourceLowering::after_call(const resource::Summary& callee, const std::vector<Passed>& passed) {
    for (std::uint32_t index = 0; index < passed.size(); ++index) {
        if (!passed[index].region.has_value()) {
            continue;
        }
        const std::optional<Designated> designated = designated_by(callee, resource::PointerVar{index});
        if (!designated.has_value()) {
            continue;
        }
        const resource::Chunk* taken = required(callee, *designated);
        if (taken == nullptr) {
            continue;
        }
        const resource::Chunk* back = given_back(callee, designated->region);
        Live* object = place_through(passed[index].pointer, passed[index].region, kernel::IntType{}).object;
        if (back == nullptr || object == nullptr) {
            continue;
        }
        object->object.state = back->state;
        if (!(back->version == taken->version)) {
            object->object.version = fresh_version();
        }
    }
}

} // namespace cppl::clangbridge::detail
