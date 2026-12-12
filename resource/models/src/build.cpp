#include "build.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>

namespace cppl::resource::models::detail {

namespace {

kernel::Term variable(std::size_t index) {
    return kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
}

const kernel::Type kInteger{kernel::kMathInteger};

} // namespace

kernel::Term Layout::logical() {
    ordered_ = ordered_ && summary_.ghost_parameters.empty() && summary_.logical_results.empty();
    summary_.logical_parameters.push_back(kInteger);
    return variable(summary_.logical_parameters.size() - 1);
}

kernel::Term Layout::ghost() {
    ordered_ = ordered_ && summary_.logical_results.empty();
    summary_.ghost_parameters.push_back(kInteger);
    return variable(summary_.logical_parameters.size() + summary_.ghost_parameters.size() - 1);
}

kernel::Term Layout::result() {
    summary_.logical_results.push_back(kInteger);
    return variable(summary_.logical_parameters.size() + summary_.ghost_parameters.size() +
                    summary_.logical_results.size() - 1);
}

PointerVar Layout::pointer() {
    ordered_ = ordered_ && summary_.pointer_results == 0;
    return PointerVar{summary_.pointer_parameters++};
}

PointerVar Layout::pointer_result() {
    return PointerVar{summary_.pointer_parameters + summary_.pointer_results++};
}

RegionVar Layout::region() {
    ordered_ = ordered_ && summary_.fresh_regions == 0;
    return RegionVar{summary_.regions++};
}

RegionVar Layout::fresh() {
    return RegionVar{summary_.regions + summary_.fresh_regions++};
}

Version Layout::version() {
    return Version{versions_++};
}

kernel::Term minus(kernel::Term left, kernel::Term right) {
    return plus(std::move(left), times(integer(-1), std::move(right)));
}

kernel::Proposition both(kernel::Proposition left, kernel::Proposition right) {
    return kernel::Proposition::conjunction(std::move(left), std::move(right));
}

kernel::Proposition either(kernel::Proposition left, kernel::Proposition right) {
    return kernel::Proposition::disjunction(std::move(left), std::move(right));
}

kernel::Proposition truth(const kernel::Term& result, kernel::Proposition condition, kernel::Proposition otherwise) {
    return either(both(equal(result, integer(1)), std::move(condition)),
                  both(equal(result, integer(0)), std::move(otherwise)));
}

Place place(Layout& layout, std::uint32_t leaves) {
    Place made;
    made.self = layout.pointer();
    made.region = layout.region();
    made.offset = layout.ghost();
    made.lo = layout.ghost();
    made.hi = layout.ghost();
    made.leaves = leaves;
    return made;
}

Provenance designation(const Place& place) {
    return Provenance{place.self, place.region, Generation{0}, place.offset, place.lo, place.hi, place.leaves};
}

Footprint whole_of(const Place& place) {
    return Footprint{place.region, Generation{0}, place.offset,
                     plus(place.offset, integer(static_cast<kernel::Wide>(place.leaves)))};
}

Chunk chunk(Footprint footprint, Fraction permission, ObjectState state, Version version) {
    return Chunk{std::move(footprint), permission, state, version};
}

Footprint span_of(RegionVar region, kernel::Term lo, kernel::Term hi) {
    return Footprint{region, Generation{0}, std::move(lo), std::move(hi)};
}

Provenance points(PointerVar pointer, RegionVar region, kernel::Term offset, kernel::Term lo, kernel::Term hi) {
    return Provenance{pointer, region, Generation{0}, std::move(offset), std::move(lo), std::move(hi), 1};
}

void keep(Summary& made, const Place& self, Fraction permission, ObjectState before, Version from, Version to) {
    made.pre.provenance.push_back(designation(self));
    made.pre.chunks.push_back(chunk(whole_of(self), permission, before, from));
    made.normal.state.chunks.push_back(chunk(whole_of(self), permission, ObjectState::Initialized, to));
}

Guarded pin(PointerVar pointer, RegionVar region, const kernel::Term& lo, const kernel::Term& hi) {
    Guarded made;
    made.pointer = pointer;
    made.provenance = points(pointer, region, lo, lo, hi);
    return made;
}

Guarded pin_of(const Elements& elements) {
    return pin(elements.elems, elements.region, integer(0), elements.size);
}

Chunk chunk_of(const Elements& elements, Fraction permission) {
    return chunk(span_of(elements.region, integer(0), elements.size), permission, ObjectState::Initialized,
                 elements.version);
}

void hold(ResourceState& state, const Elements& elements, Fraction permission) {
    state.guarded.push_back(pin_of(elements));
    state.chunks.push_back(chunk_of(elements, permission));
}

Exit exit_of(const SpecializationKey& key, const Statement& statement) {
    if (!key.may_throw) {
        return Exit::None;
    }
    return statement.on_exception == OnException::Unchanged ? Exit::Unchanged : Exit::Replaced;
}

std::string subject(const SpecializationKey& key) {
    return "'" + describe(key.operation) + "' of " + describe(key.specialization.family);
}

} // namespace cppl::resource::models::detail
