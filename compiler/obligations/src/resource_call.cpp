#include "cppl/kernel/term.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

// A call's instantiation of its callee's summary, computed from what the
// caller holds (SPEC.md MEM-019, MEM-031, MEM-032). See the header.
namespace cppl::obligations {

namespace {

using resource::Chunk;
using resource::Footprint;
using resource::Generation;
using resource::ObjectState;
using resource::PointerVar;
using resource::Provenance;
using resource::RegionVar;
using resource::Version;

ResourceRefusal refuse(std::string rule, std::string message, const source::SourceLocation& location) {
    return ResourceRefusal{std::move(rule), std::move(message), location};
}

// Where the caller stands at one call: what it holds, and how the summary's
// variables are bound so far.
struct Binding {
    const resource::Summary& callee;
    const resource::ResourceState& caller;
    const CallSite& call;
    resource::Instantiation instantiation;
    std::vector<bool> region_bound;
    std::vector<bool> ghost_bound;

    [[nodiscard]] PointerVar argument(PointerVar parameter) const {
        return call.arguments[parameter.value];
    }

    [[nodiscard]] bool null(PointerVar parameter) const {
        return std::ranges::find(caller.null, argument(parameter)) != caller.null.end();
    }

    // The caller's guarded resource of the argument, which it holds only
    // under a test of it (MEM-014).
    [[nodiscard]] const resource::Guarded* guarded(PointerVar parameter) const {
        const auto found = std::ranges::find_if(
            caller.guarded, [&](const resource::Guarded& held) { return held.pointer == argument(parameter); });
        return found == caller.guarded.end() ? nullptr : &*found;
    }

    [[nodiscard]] const Provenance* provenance(PointerVar parameter) const {
        const auto found = std::ranges::find_if(
            caller.provenance, [&](const Provenance& held) { return held.pointer == argument(parameter); });
        return found == caller.provenance.end() ? nullptr : &*found;
    }

    // A summary ghost, met by the caller's term; a literal binds nothing, and
    // the checker owes its equality to the caller's (MEM-020).
    bool ghost(const kernel::Term& summary, const kernel::Term& caller_term) {
        const auto* var = std::get_if<kernel::Var>(&summary.node);
        if (var == nullptr) {
            return true;
        }
        const std::size_t base = callee.logical_parameters.size();
        if (var->index.value < base || var->index.value - base >= ghost_bound.size()) {
            return false;
        }
        const std::size_t index = var->index.value - base;
        if (ghost_bound[index]) {
            return instantiation.logical[index] == caller_term;
        }
        ghost_bound[index] = true;
        instantiation.logical[index] = caller_term;
        return true;
    }

    // The region, generation and ghosts of a required provenance, from the
    // caller's provenance of the argument (MEM-013, MEM-019).
    std::optional<ResourceRefusal> bind(const Provenance& required, const Provenance* held) {
        if (held == nullptr) {
            return refuse("MEM-032",
                          "the caller has established nothing about what argument " +
                              std::to_string(required.pointer.value) +
                              " designates, which the callee's contract requires; a requirement is met only by "
                              "what the caller holds (RFC 0031 MSP-009)",
                          call.location);
        }
        const std::uint32_t region = required.region.value;
        if (region >= callee.regions) {
            return refuse("MEM-019", "the callee's summary names a region it does not have", call.location);
        }
        if (region_bound[region] &&
            (instantiation.regions[region] != held->region || instantiation.generations[region] != held->generation)) {
            return refuse("MEM-030",
                          "the callee's contract states two pointers in one allocation, by 'aliases' or "
                          "'disjoint', and the caller's arguments designate two",
                          call.location);
        }
        region_bound[region] = true;
        instantiation.regions[region] = held->region;
        instantiation.generations[region] = held->generation;
        if (held->stride != required.stride || !ghost(required.offset, held->offset) ||
            !ghost(required.object_lo, held->object_lo) || !ghost(required.object_hi, held->object_hi)) {
            return refuse("MEM-019",
                          "the caller's provenance of argument " + std::to_string(required.pointer.value) +
                              " differs from the callee's contract in element size or array bounds",
                          call.location);
        }
        return std::nullopt;
    }

    [[nodiscard]] std::optional<Footprint> instantiated(const Footprint& footprint,
                                                        std::span<const kernel::Term> values) const {
        if (footprint.region.value >= instantiation.regions.size()) {
            return std::nullopt;
        }
        auto lo = substitute(footprint.lo, values);
        auto hi = substitute(footprint.hi, values);
        if (!lo.has_value() || !hi.has_value()) {
            return std::nullopt;
        }
        return Footprint{
            instantiation.regions[footprint.region.value],
            Generation{instantiation.generations[footprint.region.value].value + footprint.generation.value},
            std::move(*lo), std::move(*hi)};
    }
};

// Whether a chunk the caller holds can meet one the callee requires: the whole
// where the whole is required, initialized objects where they are, and live
// ones always. A share is split, and initialized objects forgotten to
// indeterminate, by the caller's own ghost steps (MEM-018).
bool meets(const Chunk& held, const Chunk& required) {
    // Storage with no object alive, which a constructor takes, is met only by
    // such storage held whole (MEM-067).
    if (held.state == ObjectState::Absent || required.state == ObjectState::Absent) {
        return held.state == required.state && held.permission.is_whole() && required.permission.is_whole();
    }
    if (required.permission.is_whole() && !held.permission.is_whole()) {
        return false;
    }
    return required.state != ObjectState::Initialized || held.state == ObjectState::Initialized;
}

void count_versions(const resource::ResourceState& state, std::uint32_t& count) {
    for (const Chunk& chunk : state.chunks) {
        count = std::max(count, chunk.version.value + 1);
    }
    for (const resource::Guarded& guarded : state.guarded) {
        for (const Chunk& chunk : guarded.chunks) {
            count = std::max(count, chunk.version.value + 1);
        }
    }
}

} // namespace

std::expected<resource::Instantiation, ResourceRefusal> instantiate_call(const resource::Summary& callee,
                                                                         const resource::ResourceState& caller,
                                                                         const CallSite& call) {
    if (call.arguments.size() != callee.pointer_parameters || call.logical.size() != callee.logical_parameters.size()) {
        return std::unexpected(refuse("MEM-019", "the call does not pass one argument per parameter", call.location));
    }
    Binding binding{callee, caller, call, {}, {}, {}};
    resource::Instantiation& instantiation = binding.instantiation;
    instantiation.regions.assign(callee.regions, RegionVar{});
    instantiation.generations.assign(callee.regions, Generation{});
    instantiation.logical.assign(callee.ghost_parameters.size(), resource::integer(0));
    binding.region_bound.assign(callee.regions, false);
    binding.ghost_bound.assign(callee.ghost_parameters.size(), false);

    for (const Provenance& required : callee.pre.provenance) {
        if (auto refused = binding.bind(required, binding.provenance(required.pointer))) {
            return std::unexpected(*refused);
        }
    }
    // A guarded requirement binds nothing where the caller knows the argument
    // to be null; elsewhere the caller's guarded resource of it, or what it
    // holds of it outright, binds it (MEM-031).
    for (const resource::Guarded& required : callee.pre.guarded) {
        // A null argument designates nothing, so the ghosts its guard names
        // designate one element at offset 0, whose bounds the contract's
        // facts state of them; the guard is never opened (MEM-031, MEM-059).
        if (binding.null(required.pointer)) {
            if (!binding.ghost(required.provenance.offset, resource::integer(0)) ||
                !binding.ghost(required.provenance.object_lo, resource::integer(0)) ||
                !binding.ghost(required.provenance.object_hi, resource::integer(required.provenance.stride))) {
                return std::unexpected(refuse("MEM-031",
                                              "the callee's contract states the place a null argument designates "
                                              "by ghosts another argument binds",
                                              call.location));
            }
            continue;
        }
        const resource::Guarded* held = binding.guarded(required.pointer);
        const Provenance* provenance = held != nullptr ? &held->provenance : binding.provenance(required.pointer);
        if (auto refused = binding.bind(required.provenance, provenance)) {
            return std::unexpected(*refused);
        }
    }
    // A region only a requirement the null argument leaves unopened names
    // stands for storage the caller does not have.
    std::uint32_t unused = call.next_region + callee.fresh_regions;
    for (std::uint32_t region = 0; region < callee.regions; ++region) {
        if (!binding.region_bound[region]) {
            instantiation.regions[region] = RegionVar{unused++};
        }
    }

    std::vector<kernel::Term> values = call.logical;
    values.insert(values.end(), instantiation.logical.begin(), instantiation.logical.end());

    // A required chunk's version is that of the caller's chunk of exactly its
    // footprint; where there is none, the caller does not hold what the call
    // requires, and the call is refused (MEM-032; RFC 0031 MSP-009).
    std::map<std::uint32_t, Version> versions;
    const auto match = [&](const Chunk& required, std::span<const Chunk> held) -> std::optional<ResourceRefusal> {
        const std::optional<Footprint> wanted = binding.instantiated(required.footprint, values);
        if (!wanted.has_value()) {
            return refuse("MEM-019", "a footprint of the callee's contract cannot be instantiated", call.location);
        }
        // As the checker spells it too, unfolded: a caller whose chunk ends at
        // a literal splits off that spelling before the call (MEM-059).
        const Footprint checked{wanted->region, wanted->generation, instantiate_term(required.footprint.lo, values),
                                instantiate_term(required.footprint.hi, values)};
        const auto found = std::ranges::find_if(held, [&](const Chunk& chunk) {
            return (chunk.footprint == *wanted || chunk.footprint == checked) && meets(chunk, required);
        });
        if (found == held.end()) {
            return refuse("MEM-032",
                          std::string("the caller holds no ") +
                              (required.permission.is_whole() ? "whole permission over live objects"
                                                              : "share of initialized objects") +
                              " at the place the callee's contract requires; a requirement is met only by what "
                              "the caller holds (RFC 0031 MSP-009)",
                          call.location);
        }
        versions.emplace(required.version.value, found->version);
        return std::nullopt;
    };
    for (const Chunk& required : callee.pre.chunks) {
        if (auto refused = match(required, caller.chunks)) {
            return std::unexpected(*refused);
        }
    }
    for (const resource::Guarded& required : callee.pre.guarded) {
        if (binding.null(required.pointer)) {
            continue;
        }
        const resource::Guarded* held = binding.guarded(required.pointer);
        const std::span<const Chunk> source =
            held != nullptr ? std::span<const Chunk>(held->chunks) : std::span<const Chunk>(caller.chunks);
        for (const Chunk& chunk : required.chunks) {
            if (auto refused = match(chunk, source)) {
                return std::unexpected(*refused);
            }
        }
    }
    for (const Footprint& live : callee.live) {
        const std::optional<Footprint> wanted = binding.instantiated(live, values);
        if (!wanted.has_value() || std::ranges::none_of(caller.chunks, [&](const Chunk& chunk) {
                return chunk.footprint == *wanted && chunk.state != ObjectState::Absent;
            })) {
            return std::unexpected(refuse("MEM-030",
                                          "the caller holds no chunk of live objects at the place 'alive' or "
                                          "'aliases' of the callee's contract observes",
                                          call.location));
        }
    }

    // Every other version, which only an outcome holds or which a null
    // argument leaves unopened, is one the caller holds nowhere.
    std::uint32_t count = 0;
    count_versions(callee.pre, count);
    count_versions(callee.normal.state, count);
    if (callee.exceptional.has_value()) {
        count_versions(callee.exceptional->state, count);
    }
    instantiation.versions.assign(count, Version{});
    std::uint32_t fresh = call.next_version;
    for (std::uint32_t version = 0; version < count; ++version) {
        const auto found = versions.find(version);
        instantiation.versions[version] = found != versions.end() ? found->second : Version{fresh++};
    }
    for (std::uint32_t region = 0; region < callee.fresh_regions; ++region) {
        instantiation.fresh.push_back(RegionVar{call.next_region + region});
    }
    return instantiation;
}

kernel::Term instantiate_term(const kernel::Term& term, std::span<const kernel::Term> values) {
    return std::visit(
        [&](const auto& node) -> kernel::Term {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, kernel::Var>) {
                return node.index.value < values.size() ? values[node.index.value] : kernel::Term{node};
            } else if constexpr (requires { node.arguments; }) {
                Node copy = node;
                for (kernel::Term& argument : copy.arguments) {
                    argument = instantiate_term(argument, values);
                }
                return kernel::Term{std::move(copy)};
            } else {
                return kernel::Term{node};
            }
        },
        term.node);
}

} // namespace cppl::obligations
