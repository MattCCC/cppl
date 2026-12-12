#pragma once

// How the library models' summaries are built (summaries.hpp). A private
// detail of cppl_resource_models.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <expected>
#include <string>

namespace cppl::resource::models::detail {

// A summary's variables, numbered as program.hpp numbers them: logical
// parameters, then ghost parameters, then logical results; pointer parameters,
// then pointer results; parameter regions, then fresh ones. Each kind must be
// asked for in that order, which `ordered` records.
class Layout {
  public:
    explicit Layout(Summary& summary) : summary_(summary) {}

    kernel::Term logical();
    kernel::Term ghost();
    kernel::Term result();
    PointerVar pointer();
    PointerVar pointer_result();
    RegionVar region();
    RegionVar fresh();
    Version version();

    [[nodiscard]] bool ordered() const noexcept {
        return ordered_;
    }

  private:
    Summary& summary_;
    std::uint32_t versions_ = 0;
    bool ordered_ = true;
};

inline constexpr Fraction kHalf{1, 1};

[[nodiscard]] kernel::Term minus(kernel::Term left, kernel::Term right);
[[nodiscard]] kernel::Proposition both(kernel::Proposition left, kernel::Proposition right);
[[nodiscard]] kernel::Proposition either(kernel::Proposition left, kernel::Proposition right);
// `result` is 1 where `condition` holds and 0 where `otherwise` does: how a
// `bool` result is stated over `@Z`.
[[nodiscard]] kernel::Proposition truth(const kernel::Term& result, kernel::Proposition condition,
                                        kernel::Proposition otherwise);

// The place of an object of a modeled type: `self` designates it, an element
// of the array object [lo, hi] of its region whose elements are `leaves`
// apart.
struct Place {
    PointerVar self;
    RegionVar region;
    kernel::Term offset;
    kernel::Term lo;
    kernel::Term hi;
    std::uint32_t leaves = 1;
};

// A pointer parameter and its region, with ghost offset and bounds: every
// logical parameter must be asked for before it.
[[nodiscard]] Place place(Layout& layout, std::uint32_t leaves);

[[nodiscard]] Provenance designation(const Place& place);
[[nodiscard]] Footprint whole_of(const Place& place);
[[nodiscard]] Chunk chunk(Footprint footprint, Fraction permission, ObjectState state, Version version);
[[nodiscard]] Footprint span_of(RegionVar region, kernel::Term lo, kernel::Term hi);
[[nodiscard]] Provenance points(PointerVar pointer, RegionVar region, kernel::Term offset, kernel::Term lo,
                                kernel::Term hi);

// An object's own storage, `permission` of it, in state `before` at version
// `from` before the call and initialized at version `to` after it; and its
// designation by its pointer, which the caller keeps.
void keep(Summary& made, const Place& self, Fraction permission, ObjectState before, Version from, Version to);

// The pin of a container's or a view's range: a `Guarded` of `pointer` whose
// provenance is [lo, hi] of `region`, at `lo`, holding nothing (summaries.hpp).
[[nodiscard]] Guarded pin(PointerVar pointer, RegionVar region, const kernel::Term& lo, const kernel::Term& hi);

// The elements of a vector or string: the pin [0, n] of `elems` and the chunk
// [0, n), whole, initialized.
struct Elements {
    PointerVar elems;
    RegionVar region;
    kernel::Term size;
    Version version;
};

[[nodiscard]] Guarded pin_of(const Elements& elements);
[[nodiscard]] Chunk chunk_of(const Elements& elements, Fraction permission);

// Puts both into `state`.
void hold(ResourceState& state, const Elements& elements, Fraction permission);

// The summary of one family's operation. `statement` is the table's, already
// found for the key's configuration and specialization.
using Built = std::expected<Summary, std::string>;

[[nodiscard]] Built owning_summary(const SpecializationKey& key, const Statement& statement);
[[nodiscard]] Built container_summary(const SpecializationKey& key, const Statement& statement);
[[nodiscard]] Built view_summary(const SpecializationKey& key, const Statement& statement);
[[nodiscard]] Built iterator_summary(const SpecializationKey& key, const Statement& statement);

// Whether the statement's operation may exit by an exception under the key,
// and what holds there (STDOBL-049): nothing where the declaration does not
// let one out; the state before where the statement says the operation then
// has no effect; otherwise the storage replaced.
enum class Exit : std::uint8_t { None, Unchanged, Replaced };
[[nodiscard]] Exit exit_of(const SpecializationKey& key, const Statement& statement);

// "'operation' of family ...": how a refusal names what it refuses.
[[nodiscard]] std::string subject(const SpecializationKey& key);

} // namespace cppl::resource::models::detail
