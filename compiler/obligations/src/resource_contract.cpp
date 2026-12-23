#include "cppl/obligations/resource_contract.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <numeric>
#include <optional>
#include <span>
#include <string>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

// The lowering of a resource contract into its summary, and of a call into its
// instantiation (SPEC.md MEM-019, MEM-028 to MEM-032). See the header.
namespace cppl::obligations {

namespace {

using resource::Chunk;
using resource::Footprint;
using resource::Fraction;
using resource::Generation;
using resource::ObjectState;
using resource::PointerVar;
using resource::Provenance;
using resource::RegionVar;
using resource::ReleaseForm;
using resource::ReleaseToken;
using resource::Version;
using Kind = ResourceClauseKind;

const kernel::Type kZ{kernel::kMathInteger};

// The calculus, by the version a certificate binds, in a refusal of what it has
// no form for.
std::string calculus() {
    return "the resource calculus " + std::string(resource::kResourceCalculusVersion);
}

std::string describe(Kind kind) {
    switch (kind) {
        case Kind::Readable:
            return "readable";
        case Kind::Writable:
            return "writable";
        case Kind::Owns:
            return "owns";
        case Kind::Alive:
            return "alive";
        case Kind::Aliases:
            return "aliases";
        case Kind::Disjoint:
            return "disjoint";
        case Kind::Borrows:
            return "borrows";
    }
    return "an unknown clause";
}

ResourceRefusal refuse(std::string rule, std::string message, const source::SourceLocation& location) {
    return ResourceRefusal{std::move(rule), std::move(message), location};
}

kernel::Term variable(std::size_t index) {
    return kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
}

bool relates_two(Kind kind) {
    return kind == Kind::Aliases || kind == Kind::Disjoint || kind == Kind::Borrows;
}

bool capability(Kind kind) {
    return kind == Kind::Readable || kind == Kind::Writable;
}

// Classes of a contract's pointers, parameters first and the returned pointer
// last. The smaller slot represents a class, so parameters number the regions
// before the returned pointer does.
class Classes {
  public:
    explicit Classes(std::size_t slots) : parent_(slots) {
        std::iota(parent_.begin(), parent_.end(), std::size_t{0});
    }

    std::size_t find(std::size_t slot) {
        while (parent_[slot] != slot) {
            parent_[slot] = parent_[parent_[slot]];
            slot = parent_[slot];
        }
        return slot;
    }

    void unite(std::size_t first, std::size_t second) {
        const std::size_t a = find(first);
        const std::size_t b = find(second);
        parent_[std::max(a, b)] = std::min(a, b);
    }

  private:
    std::vector<std::size_t> parent_;
};

// What a pointer designates in the summary: its region and the terms of its
// provenance.
struct Designation {
    std::uint32_t region = 0;
    kernel::Term offset;
    kernel::Term lo;
    kernel::Term hi;
    std::uint32_t stride = 1;
};

struct Lowering {
    const ResourceContract& contract;
    std::size_t parameters = 0; // pointer parameters; slot `parameters` is `result`
    std::vector<bool> named;
    std::vector<bool> owned;               // a pointer parameter the precondition owns
    std::vector<bool> unguarded;           // a pointer parameter some unguarded clause names
    std::vector<std::size_t> place;        // the class of pointers stated to designate one object
    std::vector<Designation> designations; // of each pointer a clause names
    std::uint32_t regions = 0;
    bool fresh_result = false;
    std::vector<kernel::Type> ghosts;
    std::vector<kernel::Type> results;
    std::uint32_t versions = 0;

    explicit Lowering(const ResourceContract& stated)
        : contract(stated),
          parameters(stated.pointer_strides.size()),
          named(parameters + 1, false),
          owned(parameters, false),
          unguarded(parameters, false),
          place(parameters + 1, 0),
          designations(parameters + 1) {}

    // Every pointer a clause names is designated before anything is lowered.
    [[nodiscard]] const Designation& designation(std::size_t slot) const {
        return designations[slot];
    }

    [[nodiscard]] std::size_t slot(const ResourcePointer& pointer) const {
        return pointer.result ? parameters : pointer.parameter;
    }

    std::size_t ghost() {
        ghosts.push_back(kZ);
        return contract.logical_parameters.size() + ghosts.size() - 1;
    }
};

// A clause's pointers name parameters that exist, and `result` only in a
// postcondition of a function returning a pointer; each kind has its arity,
// its element counts and its positions (MEM-027, MEM-028, MEM-031). What the
// calculus has no outcome form for is refused here too (MEM-030).
std::optional<ResourceRefusal> validate(const Lowering& lowering, const ResourceClause& clause, bool postcondition) {
    const std::string name = "'" + describe(clause.kind) + "'";
    const std::size_t arity = relates_two(clause.kind) ? 2 : 1;
    if (clause.pointers.size() != arity) {
        return refuse("MEM-027", name + " takes " + std::to_string(arity) + " pointer operand(s)", clause.location);
    }
    const bool counts = clause.kind == Kind::Disjoint ? clause.extents.size() == 2
                        : capability(clause.kind)     ? clause.extents.size() <= 1
                                                      : clause.extents.empty();
    if (!counts) {
        return refuse("MEM-027", name + " states the wrong number of element counts", clause.location);
    }
    for (const ResourcePointer& pointer : clause.pointers) {
        if (pointer.result && (!postcondition || !lowering.contract.result_stride.has_value())) {
            return refuse("MEM-027",
                          name + " names 'result', which is a pointer only in a postcondition of a function "
                                 "returning one",
                          clause.location);
        }
        if (!pointer.result && pointer.parameter >= lowering.parameters) {
            return refuse("MEM-027", name + " names a pointer that is not a pointer parameter", clause.location);
        }
    }
    if (clause.kind == Kind::Borrows && (!postcondition || !clause.pointers[0].result || clause.pointers[1].result)) {
        return refuse("MEM-027",
                      "'borrows' stands only in a postcondition, with 'result' first and a parameter as its source",
                      clause.location);
    }
    if (clause.guarded) {
        if (postcondition) {
            return refuse("MEM-031", "a guarded capability stands only in a precondition", clause.location);
        }
        if (!capability(clause.kind) || !clause.extents.empty()) {
            return refuse("MEM-031",
                          "a guarded capability states only 'readable(p)' or 'writable(p)' of one object; " + name +
                              " under a null test is refused until a rule of its own is specified",
                          clause.location);
        }
    }
    if (postcondition && (clause.kind == Kind::Alive || clause.kind == Kind::Aliases)) {
        return refuse("MEM-030",
                      name + " in a postcondition observes a live object at return, which " + calculus() +
                          " has no outcome form for; it is refused until it has one",
                      clause.location);
    }
    if (postcondition && clause.kind == Kind::Disjoint && (clause.pointers[0].result || clause.pointers[1].result)) {
        return refuse("MEM-030",
                      "'disjoint' of the returned pointer in a postcondition states a fact " + calculus() +
                          " has no outcome form for; it is refused until it has one",
                      clause.location);
    }
    return std::nullopt;
}

// The designation of every pointer a clause names. A precondition's `aliases`
// and `disjoint` put their two pointers in one region, a postcondition's
// `borrows` puts `result` in its source's; a returned pointer nothing ties to a
// parameter designates a region the call creates. A pointer the precondition
// owns designates its region's first leaf; every other offset and array bound
// is a ghost parameter the call binds (MEM-030).
std::optional<ResourceRefusal> designate(Lowering& lowering) {
    const ResourceContract& contract = lowering.contract;
    Classes regions(lowering.parameters + 1);
    Classes places(lowering.parameters + 1);
    const auto visit = [&](const ResourceClause& clause, bool postcondition) {
        for (const ResourcePointer& pointer : clause.pointers) {
            lowering.named[lowering.slot(pointer)] = true;
            if (!pointer.result && !clause.guarded) {
                lowering.unguarded[pointer.parameter] = true;
            }
        }
        const bool unites = postcondition ? clause.kind == Kind::Borrows
                                          : clause.kind == Kind::Aliases || clause.kind == Kind::Disjoint;
        if (unites) {
            regions.unite(lowering.slot(clause.pointers[0]), lowering.slot(clause.pointers[1]));
        }
        if (!postcondition && clause.kind == Kind::Aliases) {
            places.unite(lowering.slot(clause.pointers[0]), lowering.slot(clause.pointers[1]));
        }
        if (!postcondition && clause.kind == Kind::Owns) {
            lowering.owned[clause.pointers[0].parameter] = true;
        }
    };
    for (const ResourceClause& clause : contract.preconditions) {
        visit(clause, false);
    }
    for (const ResourceClause& clause : contract.postconditions) {
        visit(clause, true);
    }
    // In the calculus `disjoint` compares offsets in one region; of two
    // pointers the precondition does not put in one, no outcome can say it.
    for (const ResourceClause& clause : contract.postconditions) {
        if (clause.kind == Kind::Disjoint &&
            regions.find(clause.pointers[0].parameter) != regions.find(clause.pointers[1].parameter)) {
            return refuse("MEM-030",
                          "'disjoint' in a postcondition of two pointers the precondition does not state to be in "
                          "one allocation, by 'aliases' or 'disjoint', has no outcome form in " +
                              calculus() + "; it is refused until it has one",
                          clause.location);
        }
    }

    std::map<std::size_t, std::uint32_t> region_of;
    for (std::size_t slot = 0; slot < lowering.parameters; ++slot) {
        if (lowering.named[slot] && !region_of.contains(regions.find(slot))) {
            region_of[regions.find(slot)] = lowering.regions++;
        }
    }
    const std::size_t result = lowering.parameters;
    if (lowering.named[result] && regions.find(result) == result) {
        lowering.fresh_result = true;
        region_of[result] = lowering.regions; // the first fresh region
    }
    for (std::size_t slot = 0; slot <= lowering.parameters; ++slot) {
        lowering.place[slot] = places.find(slot);
    }

    for (std::size_t slot = 0; slot < lowering.parameters; ++slot) {
        if (!lowering.named[slot]) {
            continue;
        }
        Designation designation;
        designation.region = region_of.at(regions.find(slot));
        designation.stride = contract.pointer_strides[slot];
        designation.offset = lowering.owned[slot] ? resource::integer(0) : variable(lowering.ghost());
        designation.lo = variable(lowering.ghost());
        designation.hi = variable(lowering.ghost());
        lowering.designations[slot] = std::move(designation);
    }
    // The logical results follow every logical parameter, ghosts included: the
    // value returned, then the returned pointer's offset and bounds, which the
    // caller learns only from the outcome (MEM-019).
    if (contract.logical_result.has_value()) {
        lowering.results.push_back(*contract.logical_result);
    }
    if (lowering.named[result]) {
        const std::size_t first = contract.logical_parameters.size() + lowering.ghosts.size() + lowering.results.size();
        Designation designation;
        designation.region = region_of.at(regions.find(result));
        designation.stride = contract.result_stride.value_or(1); // `validate` admits `result` only with one
        designation.offset = variable(first);
        designation.lo = variable(first + 1);
        designation.hi = variable(first + 2);
        lowering.results.insert(lowering.results.end(), {kZ, kZ, kZ});
        lowering.designations[result] = std::move(designation);
    }
    return std::nullopt;
}

Provenance provenance_of(const Lowering& lowering, std::size_t slot) {
    const Designation& designation = lowering.designation(slot);
    return Provenance{PointerVar{static_cast<std::uint32_t>(slot)},
                      RegionVar{designation.region},
                      Generation{0},
                      designation.offset,
                      designation.lo,
                      designation.hi,
                      designation.stride};
}

// The leaves `count` elements at `slot` cover, [offset, offset + count *
// stride), in `@Z` (MEM-009); one element where no count is stated.
Footprint footprint_of(const Lowering& lowering, std::size_t slot, const std::optional<kernel::Term>& count) {
    const Designation& designation = lowering.designation(slot);
    const kernel::Term stride = resource::integer(designation.stride);
    const kernel::Term length = count.has_value() ? resource::times(*count, stride) : stride;
    return Footprint{RegionVar{designation.region}, Generation{0}, designation.offset,
                     resource::plus(designation.offset, length)};
}

std::optional<kernel::Term> count_of(const ResourceClause& clause) {
    return clause.extents.empty() ? std::nullopt : std::optional<kernel::Term>(clause.extents.front());
}

// `readable` is a share of initialized objects, one half by the calculus's
// convention, which a caller splits from what it holds; `writable` the whole
// of live objects, which a caller holding initialized ones forgets to
// indeterminate first (MEM-010).
Chunk capability_chunk(const Lowering& lowering, const ResourceClause& clause, Version version) {
    const bool readable = clause.kind == Kind::Readable;
    return Chunk{footprint_of(lowering, lowering.slot(clause.pointers.front()), count_of(clause)),
                 readable ? Fraction{1, 1} : Fraction::whole(),
                 readable ? ObjectState::Initialized : ObjectState::Indeterminate, version};
}

// `disjoint(p, n, q, m)` within one region: `n == 0 || m == 0 || p + n <= q
// || q + m <= p`, over leaves (MEM-030).
kernel::Proposition non_overlap(const Lowering& lowering, const ResourceClause& clause) {
    const Footprint left = footprint_of(lowering, lowering.slot(clause.pointers[0]), clause.extents[0]);
    const Footprint right = footprint_of(lowering, lowering.slot(clause.pointers[1]), clause.extents[1]);
    const auto empty = [](const kernel::Term& count) {
        return resource::equal(count, resource::integer(0));
    };
    return kernel::Proposition::disjunction(
        empty(clause.extents[0]),
        kernel::Proposition::disjunction(empty(clause.extents[1]),
                                         kernel::Proposition::disjunction(resource::at_most(left.hi, right.lo),
                                                                          resource::at_most(right.hi, left.lo))));
}

// The clauses of one side in the order their versions are numbered: by
// pointer, kind and number of counts, so that two contracts stating the same
// resources in another order lower to one summary, atom by atom (MEM-033).
std::vector<const ResourceClause*> ordered(const Lowering& lowering, const std::vector<ResourceClause>& clauses) {
    std::vector<const ResourceClause*> order;
    order.reserve(clauses.size());
    for (const ResourceClause& clause : clauses) {
        order.push_back(&clause);
    }
    std::ranges::stable_sort(order, [&](const ResourceClause* left, const ResourceClause* right) {
        const auto key = [&](const ResourceClause* clause) {
            return std::tuple(lowering.slot(clause->pointers.front()), clause->kind, clause->extents.size());
        };
        return key(left) < key(right);
    });
    return order;
}

// A permission one clause states, over the object its pointer designates.
struct Stated {
    std::size_t place = 0;
    Fraction permission;
    const ResourceClause* clause = nullptr;
};

using Authority = std::pair<RegionVar, const ResourceClause*>;

// No two clauses of one side state more than the whole of an object, or
// release authority twice over one region (MEM-029). Two clauses of one
// pointer, or of two the precondition states to alias, state one object,
// whatever their counts.
std::optional<ResourceRefusal> excess(std::span<const Stated> stated, std::span<const Authority> authority) {
    std::map<std::size_t, Fraction> totals;
    for (const Stated& each : stated) {
        const auto [held, fresh] = totals.try_emplace(each.place, each.permission);
        if (fresh) {
            continue;
        }
        const std::optional<Fraction> total = resource::sum(held->second, each.permission);
        if (!total.has_value()) {
            return refuse("MEM-029",
                          "'" + describe(each.clause->kind) +
                              "' states more than the whole of an object other clauses already state; no state "
                              "holds both, so no caller can meet them",
                          each.clause->location);
        }
        held->second = *total;
    }
    for (std::size_t index = 0; index < authority.size(); ++index) {
        for (std::size_t other = 0; other < index; ++other) {
            if (authority[other].first == authority[index].first) {
                return refuse("MEM-029",
                              "'owns' states release authority over storage another 'owns' of this clause already "
                              "states, or that 'aliases' or 'disjoint' puts in the same allocation; it is held at "
                              "most once",
                              authority[index].second->location);
            }
        }
    }
    return std::nullopt;
}

} // namespace

std::expected<resource::Summary, ResourceRefusal> lower_resource_contract(const ResourceContract& contract) {
    Lowering lowering(contract);
    for (const ResourceClause& clause : contract.preconditions) {
        if (auto refused = validate(lowering, clause, false)) {
            return std::unexpected(*refused);
        }
    }
    for (const ResourceClause& clause : contract.postconditions) {
        if (auto refused = validate(lowering, clause, true)) {
            return std::unexpected(*refused);
        }
    }
    if (auto refused = designate(lowering)) {
        return std::unexpected(*refused);
    }

    resource::Summary summary;
    summary.symbol = contract.symbol;
    summary.implementation = contract.implementation;
    summary.origin = resource::SummaryOrigin::Checked;
    summary.logical_parameters = contract.logical_parameters;
    summary.pointer_parameters = static_cast<std::uint32_t>(lowering.parameters);
    summary.preconditions = contract.predicates;
    summary.exceptional = contract.exceptional;

    // The precondition (MEM-030, MEM-031, MEM-032). Every parameter an
    // unguarded clause names, on either side, has its provenance among the
    // persistent facts the caller must hold: what the outcome hands back is
    // stated of storage the caller already designates.
    for (std::size_t slot = 0; slot < lowering.parameters; ++slot) {
        if (lowering.named[slot] && lowering.unguarded[slot]) {
            summary.pre.provenance.push_back(provenance_of(lowering, slot));
        }
    }
    std::vector<Stated> stated;
    std::vector<Authority> authority;
    // A share the precondition takes and the postcondition gives back is the
    // same contents: no one holds the whole while a share is out, so nothing
    // wrote them (MEM-010).
    std::vector<std::pair<const ResourceClause*, Version>> shares;
    for (const ResourceClause* each : ordered(lowering, contract.preconditions)) {
        const ResourceClause& clause = *each;
        const std::size_t first = lowering.slot(clause.pointers.front());
        switch (clause.kind) {
            case Kind::Readable:
            case Kind::Writable: {
                Chunk chunk = capability_chunk(lowering, clause, Version{lowering.versions++});
                stated.push_back(Stated{lowering.place[first], chunk.permission, &clause});
                if (clause.guarded) {
                    resource::Guarded guarded;
                    guarded.pointer = PointerVar{static_cast<std::uint32_t>(first)};
                    guarded.provenance = provenance_of(lowering, first);
                    guarded.chunks.push_back(std::move(chunk));
                    summary.pre.guarded.push_back(std::move(guarded));
                    break;
                }
                if (clause.kind == Kind::Readable) {
                    shares.emplace_back(&clause, chunk.version);
                }
                summary.pre.chunks.push_back(std::move(chunk));
                break;
            }
            case Kind::Owns: {
                const RegionVar region{lowering.designation(first).region};
                authority.emplace_back(region, &clause);
                summary.pre.releases.push_back(ReleaseToken{region, ReleaseForm::Unspecified, {}});
                break;
            }
            case Kind::Alive:
                summary.live.push_back(footprint_of(lowering, first, std::nullopt));
                break;
            case Kind::Aliases:
                // One region and generation by construction; one offset owed, and
                // the object alive.
                summary.preconditions.push_back(
                    resource::equal(lowering.designation(first).offset,
                                    lowering.designation(lowering.slot(clause.pointers[1])).offset));
                summary.live.push_back(footprint_of(lowering, first, std::nullopt));
                break;
            case Kind::Disjoint:
                summary.preconditions.push_back(non_overlap(lowering, clause));
                break;
            case Kind::Borrows:
                break; // refused by `validate`
        }
    }
    if (auto refused = excess(stated, authority)) {
        return std::unexpected(*refused);
    }
    // What a capability covers lies within the object or array its pointer
    // designates: a pointer past it designates no object to read or write
    // (C++ [basic.compound], [expr.add]; MEM-059). The caller meets this from
    // its own provenance; the body reads it from its context. Of a guarded
    // one it is stated of the ghosts the guard's provenance names, which mean
    // something only where a null test opens the guard: a caller passing a
    // null pointer binds them to one element at offset 0 (MEM-031).
    for (const ResourceClause* each : ordered(lowering, contract.preconditions)) {
        const ResourceClause& clause = *each;
        if (clause.kind != Kind::Readable && clause.kind != Kind::Writable) {
            continue;
        }
        const std::size_t first = lowering.slot(clause.pointers.front());
        const Designation& designation = lowering.designation(first);
        const Footprint covered = footprint_of(lowering, first, count_of(clause));
        for (kernel::Proposition bound :
             {resource::at_most(designation.lo, designation.offset), resource::at_most(covered.hi, designation.hi)}) {
            if (std::ranges::find(summary.preconditions, bound) == summary.preconditions.end()) {
                summary.preconditions.push_back(std::move(bound));
            }
        }
    }

    // The normal outcome: exactly what the postcondition states. Nothing the
    // precondition took comes back unless it is stated again (MEM-032).
    stated.clear();
    std::vector<Authority> returned;
    if (lowering.named[lowering.parameters]) {
        summary.normal.state.provenance.push_back(provenance_of(lowering, lowering.parameters));
    }
    for (const ResourceClause* each : ordered(lowering, contract.postconditions)) {
        const ResourceClause& clause = *each;
        const std::size_t first = lowering.slot(clause.pointers.front());
        switch (clause.kind) {
            case Kind::Readable:
            case Kind::Writable: {
                std::optional<Version> version;
                if (clause.kind == Kind::Readable) {
                    const auto kept = std::ranges::find_if(shares, [&](const auto& share) {
                        return share.first != nullptr && share.first->pointers == clause.pointers &&
                               share.first->extents == clause.extents;
                    });
                    if (kept != shares.end()) {
                        version = kept->second;
                        kept->first = nullptr;
                    }
                }
                if (!version.has_value()) {
                    version = Version{lowering.versions++};
                }
                Chunk chunk = capability_chunk(lowering, clause, *version);
                stated.push_back(Stated{lowering.place[first], chunk.permission, &clause});
                summary.normal.state.chunks.push_back(std::move(chunk));
                break;
            }
            case Kind::Owns: {
                const RegionVar region{lowering.designation(first).region};
                if (std::ranges::none_of(summary.pre.releases,
                                         [&](const ReleaseToken& token) { return token.region == region; })) {
                    return std::unexpected(refuse(
                        "MEM-030",
                        clause.pointers.front().result
                            ? "'owns(result)' of storage the precondition does not own states authority whose release "
                              "form no outcome of " +
                                  calculus() + " can carry; it is refused until one can"
                            : "'owns' in the postcondition hands back authority the precondition did not take; a "
                              "postcondition never mints authority",
                        clause.location));
                }
                returned.emplace_back(region, &clause);
                summary.normal.state.releases.push_back(ReleaseToken{region, ReleaseForm::Unspecified, {}});
                break;
            }
            case Kind::Disjoint:
                summary.normal.facts.push_back(non_overlap(lowering, clause));
                break;
            case Kind::Borrows: // the returned pointer's provenance, stated above (MEM-030)
            case Kind::Alive:   // refused by `validate`
            case Kind::Aliases: // refused by `validate`
                break;
        }
    }
    if (auto refused = excess(stated, returned)) {
        return std::unexpected(*refused);
    }

    // The guarantees state the value returned as variable n; the summary
    // numbers it after the ghost parameters (MEM-019).
    for (const kernel::Proposition& guarantee : contract.guarantees) {
        summary.normal.facts.push_back(kernel::shift(guarantee, static_cast<std::uint32_t>(lowering.ghosts.size()),
                                                     static_cast<std::uint32_t>(contract.logical_parameters.size())));
    }
    summary.ghost_parameters = lowering.ghosts;
    summary.logical_results = lowering.results;
    summary.pointer_results = contract.result_stride.has_value() ? 1 : 0;
    summary.regions = lowering.regions;
    summary.fresh_regions = lowering.fresh_result ? 1 : 0;
    return summary;
}

std::optional<kernel::Term> substitute(const kernel::Term& term, std::span<const kernel::Term> values) {
    struct Visitor {
        std::span<const kernel::Term> values;

        [[nodiscard]] std::optional<std::vector<kernel::Term>> each(const std::vector<kernel::Term>& terms) const {
            std::vector<kernel::Term> replaced;
            replaced.reserve(terms.size());
            for (const kernel::Term& argument : terms) {
                std::optional<kernel::Term> next = substitute(argument, values);
                if (!next.has_value()) {
                    return std::nullopt;
                }
                replaced.push_back(std::move(*next));
            }
            return replaced;
        }

        std::optional<kernel::Term> operator()(const kernel::Var& var) const {
            if (var.index.value >= values.size()) {
                return std::nullopt;
            }
            return values[var.index.value];
        }
        std::optional<kernel::Term> operator()(const kernel::Literal& literal) const {
            return kernel::Term{literal};
        }
        std::optional<kernel::Term> operator()(const kernel::FloatLiteral& literal) const {
            return kernel::Term{literal};
        }
        std::optional<kernel::Term> operator()(const kernel::Call& call) const {
            auto arguments = each(call.arguments);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::Call{call.callee, std::move(*arguments)}};
        }
        std::optional<kernel::Term> operator()(const kernel::Prim& prim) const {
            auto arguments = each(prim.arguments);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            // A sum or product of `@Z` is built again as the rules build it,
            // so a substituted bound is spelled as the checker spells it.
            if (prim.type == kernel::kMathInteger && arguments->size() == 2 &&
                (prim.op == kernel::PrimOp::AddWrap || prim.op == kernel::PrimOp::MulWrap)) {
                return prim.op == kernel::PrimOp::AddWrap
                           ? resource::plus(std::move((*arguments)[0]), std::move((*arguments)[1]))
                           : resource::times(std::move((*arguments)[0]), std::move((*arguments)[1]));
            }
            return kernel::Term{kernel::Prim{prim.op, prim.type, std::move(*arguments)}};
        }
        std::optional<kernel::Term> operator()(const kernel::Projection& projection) const {
            auto arguments = each(projection.arguments);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::Projection{projection.domain, projection.index, std::move(*arguments)}};
        }
        std::optional<kernel::Term> operator()(const kernel::Element& element) const {
            auto arguments = each(element.arguments);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::Element{element.domain, std::move(*arguments)}};
        }
        std::optional<kernel::Term> operator()(const kernel::FloatPrim& prim) const {
            auto arguments = each(prim.arguments);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::FloatPrim{prim.op, prim.type, std::move(*arguments)}};
        }
    };
    return std::visit(Visitor{values}, term.node);
}

} // namespace cppl::obligations
