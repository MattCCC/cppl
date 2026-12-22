// Summaries: their well-formedness and their instantiation at a call, a
// return or an unwind (SPEC.md MEM-019).

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kSummaries = "MEM-019";

struct Instantiator {
    const Mapping& mapping;
    std::string failure;

    bool region(RegionVar& region, Generation* generation) {
        if (region.value >= mapping.regions.size()) {
            failure = "a summary region outside its instantiation";
            return false;
        }
        const auto& [caller, offset] = mapping.regions[region.value];
        region = caller;
        if (generation != nullptr) {
            if (generation->value > std::numeric_limits<std::uint32_t>::max() - offset) {
                failure = "a generation past the checker's bound";
                return false;
            }
            generation->value += offset;
        }
        return true;
    }

    bool pointer(PointerVar& pointer) {
        if (pointer.value >= mapping.pointers.size()) {
            failure = "a summary pointer outside its instantiation";
            return false;
        }
        pointer = mapping.pointers[pointer.value];
        return true;
    }

    bool version(Version& version) {
        if (!mapping.versions) {
            return true;
        }
        if (version.value >= mapping.versions->size()) {
            failure = "a summary version outside its instantiation";
            return false;
        }
        version = (*mapping.versions)[version.value];
        return true;
    }

    kernel::Term term(const kernel::Term& term) const {
        return substitute(term, mapping.logical);
    }

    bool chunk(Chunk& chunk) {
        chunk.footprint.lo = term(chunk.footprint.lo);
        chunk.footprint.hi = term(chunk.footprint.hi);
        return region(chunk.footprint.region, &chunk.footprint.generation) && version(chunk.version);
    }

    bool fact(Provenance& fact) {
        fact.offset = term(fact.offset);
        fact.object_lo = term(fact.object_lo);
        fact.object_hi = term(fact.object_hi);
        return pointer(fact.pointer) && region(fact.region, &fact.generation);
    }

    bool extent(RegionExtent& extent) {
        extent.leaves = term(extent.leaves);
        return region(extent.region, nullptr);
    }

    bool state(ResourceState& state) {
        for (auto& item : state.chunks) {
            if (!chunk(item)) {
                return false;
            }
        }
        for (auto& token : state.releases) {
            if (!region(token.region, nullptr)) {
                return false;
            }
        }
        for (auto& item : state.provenance) {
            if (!fact(item)) {
                return false;
            }
        }
        for (auto& item : state.extents) {
            if (!extent(item)) {
                return false;
            }
        }
        for (auto& item : state.null) {
            if (!pointer(item)) {
                return false;
            }
        }
        for (auto& guarded : state.guarded) {
            if (!pointer(guarded.pointer) || !fact(guarded.provenance)) {
                return false;
            }
            for (auto& item : guarded.chunks) {
                if (!chunk(item)) {
                    return false;
                }
            }
            for (auto& token : guarded.releases) {
                if (!region(token.region, nullptr)) {
                    return false;
                }
            }
            for (auto& item : guarded.extents) {
                if (!extent(item)) {
                    return false;
                }
            }
        }
        // A stored leaf's holder; what a closed one owns names no variable.
        for (auto& stored : state.stored) {
            if (!chunk(stored.holder) || (stored.opened && !pointer(*stored.opened))) {
                return false;
            }
        }
        return true;
    }
};

template <typename Visit> void each_token(const ResourceState& state, const Visit& visit) {
    for (const auto& token : state.releases) {
        visit(token);
    }
    for (const auto& guarded : state.guarded) {
        for (const auto& token : guarded.releases) {
            visit(token);
        }
    }
}

template <typename Visit> void each_chunk(const ResourceState& state, const Visit& visit) {
    for (const auto& chunk : state.chunks) {
        visit(chunk);
    }
    for (const auto& guarded : state.guarded) {
        for (const auto& chunk : guarded.chunks) {
            visit(chunk);
        }
    }
    for (const auto& stored : state.stored) {
        visit(stored.holder);
    }
}

// A summary's stored leaves are closed: no pointer of the caller holds what
// they own across the call (MEM-071).
Checked<void> stored_closed(const Summary& summary, const ResourceState& state) {
    for (const auto& stored : state.stored) {
        if (stored.opened) {
            return refuse("MEM-071", "summary of " + summary.symbol + " holds a stored leaf open");
        }
    }
    return {};
}

// No summary holds an automatic object's authority: only the scope that
// acquired it releases it. An outcome's unspecified authority must be one the
// call handed over, so the call can give its form back.
Checked<void> tokens_well_formed(const Summary& summary, const ResourceState& state, bool outcome) {
    bool good = true;
    each_token(state, [&](const ReleaseToken& token) {
        if (token.form == ReleaseForm::ScopeEnd) {
            good = false;
        }
        if (outcome && token.form == ReleaseForm::Unspecified &&
            (token.region.value >= summary.regions ||
             !contains(summary.pre.releases, ReleaseToken{token.region, ReleaseForm::Unspecified, {}}))) {
            good = false;
        }
    });
    if (!good) {
        return refuse(kSummaries, "summary of " + summary.symbol +
                                      " holds the authority of an automatic object, or gives back an "
                                      "unspecified authority the call did not hand over");
    }
    return {};
}

Checked<void> facts_in_scope(const Summary& summary, std::span<const kernel::Proposition> facts,
                             std::uint32_t logical) {
    return context_in_scope(facts, logical, "summary of " + summary.symbol);
}

} // namespace

Checked<ResourceState> instantiate(const ResourceState& state, const Mapping& mapping) {
    ResourceState result = state;
    Instantiator instantiator{mapping, {}};
    if (!instantiator.state(result)) {
        return refuse(kSummaries, instantiator.failure);
    }
    return result;
}

std::vector<kernel::Proposition> instantiate(std::span<const kernel::Proposition> facts, const Mapping& mapping) {
    std::vector<kernel::Proposition> result;
    result.reserve(facts.size());
    for (const auto& fact : facts) {
        result.push_back(substitute(fact, mapping.logical));
    }
    return result;
}

Checked<void> summary_well_formed(const Summary& summary) {
    if (summary.symbol.empty() || summary.implementation.empty()) {
        return refuse("MEM-021", "a summary without a semantic or implementation identity");
    }
    const std::size_t parameters = summary.logical_parameters.size() + summary.ghost_parameters.size();
    const std::size_t results = summary.logical_results.size();
    if (parameters + results > kMaxVariables || summary.pointer_parameters > kMaxVariables ||
        summary.pointer_results > kMaxVariables || summary.regions > kMaxVariables ||
        summary.fresh_regions > kMaxVariables || summary.origin > SummaryOrigin::Asserted) {
        return refuse("MEM-021", "summary of " + summary.symbol + " is past the checker's bounds");
    }
    const auto n = static_cast<std::uint32_t>(parameters);
    const auto r = static_cast<std::uint32_t>(results);
    const std::uint32_t m = summary.pointer_parameters;
    const std::uint32_t k = summary.regions;
    const std::string where = "summary of " + summary.symbol;
    if (auto fits = state_in_scope(summary.pre, Scope{n, m, k}, where); !fits) {
        return fits;
    }
    if (auto fits = facts_in_scope(summary, summary.preconditions, n); !fits) {
        return fits;
    }
    for (const auto& footprint : summary.live) {
        if (footprint.region.value >= k || !in_scope(footprint.lo, n) || !in_scope(footprint.hi, n)) {
            return refuse(kSummaries, where + " names a live place outside its parameters");
        }
    }
    if (summary.live.size() > kMaxAtoms) {
        return refuse("MEM-021", where + " names more live places than the checker's bound");
    }
    const Scope outcome{n + r, m + summary.pointer_results, k + summary.fresh_regions};
    if (auto fits = state_in_scope(summary.normal.state, outcome, where); !fits) {
        return fits;
    }
    if (auto fits = facts_in_scope(summary, summary.normal.facts, n + r); !fits) {
        return fits;
    }
    if (summary.exceptional) {
        if (auto fits = state_in_scope(summary.exceptional->state, Scope{n, m, k + summary.fresh_regions}, where);
            !fits) {
            return fits;
        }
        if (auto fits = facts_in_scope(summary, summary.exceptional->facts, n); !fits) {
            return fits;
        }
    }
    if (auto good = tokens_well_formed(summary, summary.pre, false); !good) {
        return good;
    }
    if (auto good = stored_closed(summary, summary.pre); !good) {
        return good;
    }
    if (auto good = stored_closed(summary, summary.normal.state); !good) {
        return good;
    }
    if (summary.exceptional) {
        if (auto good = stored_closed(summary, summary.exceptional->state); !good) {
            return good;
        }
    }
    if (auto good = tokens_well_formed(summary, summary.normal.state, true); !good) {
        return good;
    }
    if (summary.exceptional) {
        if (auto good = tokens_well_formed(summary, summary.exceptional->state, true); !good) {
            return good;
        }
    }
    return {};
}

std::uint64_t versions_named(const Summary& summary) {
    std::uint64_t count = 0;
    const auto visit = [&](const Chunk& chunk) {
        count = std::max<std::uint64_t>(count, std::uint64_t{chunk.version.value} + 1);
    };
    each_chunk(summary.pre, visit);
    each_chunk(summary.normal.state, visit);
    if (summary.exceptional) {
        each_chunk(summary.exceptional->state, visit);
    }
    return count;
}

} // namespace cppl::resource::detail
