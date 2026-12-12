// The summaries of std::unique_ptr<T> and std::make_unique<T> (SPEC.md
// STDOBL-050, STDOBL-058).
//
// The owned object is one leaf of a region of its own, P, created by `new`:
// `owned` designates it, and its chunk, its `delete` authority and its extent
// go with it. An operation that destroys it takes them guarded by `owned`
// (MEM-014), which a caller meets by holding them, by holding the guard, or
// by `owned` being null (MEM-019), so one summary serves every state. One that
// transfers it changes nothing the state holds: the producer gives the
// receiving unique_ptr the transferring one's `owned`, and the transferring
// one the null pointer the summary returns.

#include "build.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <expected>
#include <string>

namespace cppl::resource::models::detail {

namespace {

using O = Operation;

ReleaseToken authority(RegionVar region) {
    return ReleaseToken{region, ReleaseForm::DeleteScalar, {}};
}

RegionExtent extent(RegionVar region) {
    return RegionExtent{region, integer(1), StorageKind::Dynamic};
}

Chunk object_of(RegionVar region, Version version) {
    return chunk(span_of(region, integer(0), integer(1)), Fraction::whole(), ObjectState::Initialized, version);
}

// The owned object of `owned`, guarded by it: what destroying it takes.
Guarded owning(PointerVar owned, RegionVar region, Version version) {
    Guarded made;
    made.pointer = owned;
    made.provenance = points(owned, region, integer(0), integer(0), integer(1));
    made.chunks.push_back(object_of(region, version));
    made.releases.push_back(authority(region));
    made.extents.push_back(extent(region));
    return made;
}

// The owned object of `owned`, held: what `new T` leaves.
void own(ResourceState& state, PointerVar owned, RegionVar region, Version version) {
    state.provenance.push_back(points(owned, region, integer(0), integer(0), integer(1)));
    state.chunks.push_back(object_of(region, version));
    state.releases.push_back(authority(region));
    state.extents.push_back(extent(region));
}

bool holds_state(Holding holding) {
    return holding == Holding::Empty || holding == Holding::Engaged || holding == Holding::Maybe;
}

// The holdings each operation is stated for: the object's state where the
// operation's outcome depends on it, `Known` (any) where it does not.
std::expected<void, std::string> stated_for(const SpecializationKey& key) {
    const bool observes = key.operation == O::Get || key.operation == O::Test || key.operation == O::Release ||
                          key.operation == O::Dereference || key.operation == O::Arrow;
    const bool object = observes ? holds_state(key.object) : key.object == Holding::Known;
    const bool operand = key.operation == O::ResetTo ? holds_state(key.operand) : key.operand == Holding::Known;
    if (!object || !operand) {
        return std::unexpected(subject(key) + " is not stated for a unique_ptr that is " + describe(key.object) +
                               " with an operand that is " + describe(key.operand) + " (SPEC.md STDOBL-058)");
    }
    if ((key.operation == O::Dereference || key.operation == O::Arrow) && key.object != Holding::Engaged) {
        return std::unexpected(subject(key) + " requires a unique_ptr that is not null, and the unique_ptr is " +
                               describe(key.object) + " (SPEC.md STDOBL-048)");
    }
    const bool moves = key.operation == O::MoveConstruct || key.operation == O::MoveAssign || key.operation == O::Swap;
    if (moves && key.operand_leaves != key.object_leaves) {
        return std::unexpected(subject(key) + " is given an operand of " + std::to_string(key.operand_leaves) +
                               " leaves, and a unique_ptr of " + std::to_string(key.object_leaves) +
                               " (SPEC.md STDOBL-057)");
    }
    if (key.operation == O::MakeUnique && key.arguments > 1) {
        return std::unexpected("std::make_unique of " + std::to_string(key.arguments) +
                               " arguments is not stated: a scalar is made from none or one (SPEC.md STDOBL-058)");
    }
    return {};
}

// What `owned` designates where the operation observes it.
void observed(Summary& made, Holding holding, PointerVar owned, RegionVar region, Version version) {
    switch (holding) {
        case Holding::Engaged:
            made.pre.provenance.push_back(points(owned, region, integer(0), integer(0), integer(1)));
            break;
        case Holding::Empty:
            made.pre.null.push_back(owned);
            break;
        case Holding::Maybe:
            made.pre.guarded.push_back(owning(owned, region, version));
            made.normal.state.guarded.push_back(owning(owned, region, version));
            break;
        case Holding::Known:
        case Holding::Unknown:
            break;
    }
}

// What a returned pointer `result` designates, given what `owned` did.
void returned(Summary& made, Holding holding, PointerVar result, RegionVar region) {
    if (holding == Holding::Engaged) {
        made.normal.state.provenance.push_back(points(result, region, integer(0), integer(0), integer(1)));
    } else if (holding == Holding::Empty) {
        made.normal.state.null.push_back(result);
    }
}

} // namespace

Built owning_summary(const SpecializationKey& key, const Statement& statement) {
    if (const std::expected<void, std::string> stated = stated_for(key); !stated) {
        return std::unexpected(stated.error());
    }
    const Exit exit = exit_of(key, statement);
    if (exit == Exit::Replaced) {
        return std::unexpected(subject(key) +
                               " is stated to throw nothing, and the declaration the call resolves to lets an "
                               "exception out, which no state of a unique_ptr is stated for (SPEC.md STDOBL-049)");
    }
    Summary made;
    Layout layout(made);
    const Place self = place(layout, key.object_leaves);
    const Version before = layout.version();

    switch (key.operation) {
        case O::DefaultConstruct: {
            keep(made, self, Fraction::whole(), ObjectState::Absent, before, layout.version());
            made.normal.state.null.push_back(layout.pointer_result());
            break;
        }
        case O::MakeUnique: {
            ResourceState unchanged;
            if (key.arguments == 1) {
                const Place argument = place(layout, 1);
                made.pre.provenance.push_back(designation(argument));
                made.pre.chunks.push_back(chunk(whole_of(argument), kHalf, ObjectState::Initialized, layout.version()));
                made.normal.state.chunks.push_back(made.pre.chunks.back());
                unchanged.chunks.push_back(made.pre.chunks.back());
            }
            keep(made, self, Fraction::whole(), ObjectState::Absent, before, layout.version());
            unchanged.chunks.push_back(made.pre.chunks.back());
            const RegionVar region = layout.fresh();
            own(made.normal.state, layout.pointer_result(), region, layout.version());
            if (exit == Exit::Unchanged) {
                made.exceptional = Outcome{unchanged, {}};
            }
            break;
        }
        case O::MoveConstruct:
        case O::Swap: {
            // Nothing owned moves in the state: the producer gives the
            // receiving unique_ptr the other's `owned` (see above).
            const bool constructs = key.operation == O::MoveConstruct;
            keep(made, self, Fraction::whole(), constructs ? ObjectState::Absent : ObjectState::Initialized, before,
                 layout.version());
            const Place other = place(layout, key.operand_leaves);
            keep(made, other, Fraction::whole(), ObjectState::Initialized, layout.version(), layout.version());
            if (constructs) {
                made.normal.state.null.push_back(layout.pointer_result());
            }
            break;
        }
        case O::MoveAssign:
        case O::NullAssign:
        case O::Reset:
        case O::Destroy:
        case O::ResetTo: {
            // The object owned before is destroyed: its `delete` takes it.
            const PointerVar owned = layout.pointer();
            const RegionVar region = layout.region();
            keep(made, self, Fraction::whole(), ObjectState::Initialized, before, layout.version());
            made.pre.guarded.push_back(owning(owned, region, layout.version()));
            if (key.operation == O::ResetTo) {
                // `reset(p)` takes ownership of what `p` owns (STDOBL-048): it is
                // required as `new T` left it, and kept where the caller holds it.
                const PointerVar taken = layout.pointer();
                const RegionVar taken_region = layout.region();
                const Version held = key.operand == Holding::Empty ? Version{} : layout.version();
                if (key.operand == Holding::Engaged) {
                    own(made.pre, taken, taken_region, held);
                    made.normal.state.chunks.push_back(made.pre.chunks.back());
                    made.normal.state.releases.push_back(made.pre.releases.back());
                } else {
                    observed(made, key.operand, taken, taken_region, held);
                }
            }
            if (key.operation == O::MoveAssign) {
                const Place other = place(layout, key.operand_leaves);
                keep(made, other, Fraction::whole(), ObjectState::Initialized, layout.version(), layout.version());
            }
            if (key.operation != O::Destroy && key.operation != O::ResetTo) {
                made.normal.state.null.push_back(layout.pointer_result());
            }
            break;
        }
        case O::Get:
        case O::Dereference:
        case O::Arrow:
        case O::Test:
        case O::Release: {
            const bool releases = key.operation == O::Release;
            const PointerVar owned = layout.pointer();
            const RegionVar region = layout.region();
            const Version held = key.object == Holding::Maybe ? layout.version() : Version{};
            keep(made, self, releases ? Fraction::whole() : kHalf, ObjectState::Initialized, before,
                 releases ? layout.version() : before);
            if (releases && key.object == Holding::Maybe) {
                // The guard passes from `owned` to the pointer returned.
                made.pre.guarded.push_back(owning(owned, region, held));
                made.normal.state.guarded.push_back(owning(layout.pointer_result(), region, held));
            } else if (key.operation == O::Test) {
                observed(made, key.object, owned, region, held);
                const kernel::Term result = layout.result();
                made.normal.facts.push_back(key.object == Holding::Engaged ? equal(result, integer(1))
                                            : key.object == Holding::Empty
                                                ? equal(result, integer(0))
                                                : either(equal(result, integer(0)), equal(result, integer(1))));
            } else {
                observed(made, key.object, owned, region, held);
                returned(made, key.object, layout.pointer_result(), region);
            }
            if (releases) {
                made.normal.state.null.push_back(layout.pointer_result());
            }
            break;
        }
        default:
            return std::unexpected(subject(key) + " has no summary (SPEC.md STDOBL-057)");
    }
    if (!layout.ordered()) {
        return std::unexpected(subject(key) + ": the summary's variables are out of order");
    }
    return made;
}

} // namespace cppl::resource::models::detail
