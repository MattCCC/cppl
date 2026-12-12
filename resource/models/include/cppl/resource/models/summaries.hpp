#pragma once

#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/program.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::resource::models {

// The resource summaries of the library models (SPEC.md STDOBL-056 to
// STDOBL-062; RFC 0031 MSP-022, MSP-053 b): a statement of the table, made a
// summary of the resource calculus (cppl/resource/program.hpp) for one call.
//
// Every summary is `SummaryOrigin::Asserted`. Its implementation identity is
// the statement's (`implementation_identity`) followed by the key below, so a
// producer that asserts it and the checker's catalog derive the same summary
// from the same text, and a summary asserted under one configuration, one
// layout or one state of its object is never taken for another's.
//
// What the summaries hold of an object is stated in its terms:
//
//   - its own storage: a chunk of `object_leaves` leaves at its place, whole
//     for an operation that may change it and half for one that only reads it;
//   - a vector's or a string's elements: the chunk [0, n) of a region of their
//     own, all initialized, and a *pin* -- a `Guarded` of a pointer the
//     producer keeps for the container, `elems`, with no chunk, whose
//     provenance is [0, n] of that region. The pin is linear, so n is never
//     misstated by splitting the chunk; an operation that may replace the
//     storage takes both and gives back new ones in a fresh region;
//   - a unique_ptr's owned object: a pointer the producer keeps for it,
//     `owned`, with the object's chunk, its `delete` authority and its extent;
//   - a span's view: a pin of a pointer the producer keeps for it, `data`,
//     whose provenance is the range [a, a+m] it views;
//   - an iterator: a pointer value whose provenance is its range, and whose
//     validity is that a chunk of exactly that range is held alive.
//
// That `elems`, `owned` and `data` are the pointers of the object the call is
// made on is source-to-model correspondence of the producer (TRUST.md
// TCB-LIB-019). A producer must never test `elems` or `data` against the null
// pointer: the test opens the pin, after which no summary can be called on the
// container.

// How the object a call is made on, or its operand, holds what the model is
// about.
enum class Holding : std::uint8_t {
    // A vector, string, span, array or iterator whose state the caller holds.
    Known,
    // A vector or string an exceptional exit left in a state no model states
    // (STDOBL-049): its own storage only. It may be destroyed, cleared or
    // assigned, and nothing else.
    Unknown,
    // A unique_ptr whose pointer is null.
    Empty,
    // A unique_ptr that owns one object.
    Engaged,
    // A unique_ptr that may own one, guarded by its pointer (MEM-014).
    Maybe,
};

// Which comparison of two iterators a `Compare` makes.
enum class Comparison : std::uint8_t { Equal, NotEqual, Less, LessEqual, Greater, GreaterEqual };

// Everything a summary depends on beyond the statement: what the producer reads
// from Clang at the call.
struct SpecializationKey {
    Configuration configuration;
    Specialization specialization;
    Operation operation = Operation::Size;
    // The object's leaf count (MEM-009), as the producer's layout gives it.
    std::uint32_t object_leaves = 0;
    // The operand's, where the operand is an object of a modeled type.
    std::uint32_t operand_leaves = 0;
    // `N` of an `array<T, N>`, for the array's own operations and a span made
    // from one.
    std::uint32_t extent = 0;
    // For a span made from a container, the container's family.
    std::optional<Family> source;
    Holding object = Holding::Known;
    Holding operand = Holding::Known;
    Comparison comparison = Comparison::Equal;
    // The C++ arguments a call passes where an operation has several forms:
    // make_unique's (0 or 1), subspan's (1 or 2).
    std::uint32_t arguments = 0;
    // Whether the declaration Clang resolved the call to may exit by an
    // exception (STDOBL-049): not `noexcept`, or `noexcept(false)`.
    bool may_throw = false;
    // The callee's semantic identity, Clang's USR.
    std::string symbol;

    friend bool operator==(const SpecializationKey&, const SpecializationKey&) = default;
};

// The summary of the call `key` describes, or why there is none, by name.
[[nodiscard]] std::expected<Summary, std::string> summary(const SpecializationKey& key);

// The implementation identity a summary of `key` has: `cppl-model:`, the
// statement and configuration, then the key's fields, the symbol last. Fails
// where the table has no statement for it.
[[nodiscard]] std::expected<std::string, std::string> implementation_of(const SpecializationKey& key);

// The key an implementation identity encodes, or nothing where it is not one
// this catalog's version writes. The parse is exact: every field, in order.
[[nodiscard]] std::optional<SpecializationKey> parse_key(std::string_view implementation);

// The component of a certificate binding's configuration (RFC 0032 CLI-030)
// that names the library models' configuration: `library-models=c++20/libstdc++-16`.
[[nodiscard]] std::string configuration_component(const Configuration& configuration);

// The configuration the `library-models` component of a binding's
// configuration names: `key=value` components joined by `;`. Nothing where
// there is no such component, or it names no configuration.
[[nodiscard]] std::optional<Configuration> configuration_of(std::string_view binding_configuration);

// The catalog `cppl-recheck` hands the resource checker: the summary of each
// key that is bound to the configuration `binding_configuration` names. A key
// of another configuration, and one the table has no summary for, yields no
// entry, so an import asserting it is refused (fail closed).
[[nodiscard]] std::vector<Summary> library_summaries(std::string_view binding_configuration,
                                                     std::span<const SpecializationKey> keys);

// Whether every variable, pointer and region each part of `summary` mentions
// is one it declares for that part: the pre-state, the preconditions and the
// live places only parameters, an exceptional exit no result, and fresh
// regions only outcomes (program.hpp). Every summary above is checked by it.
[[nodiscard]] bool well_formed(const Summary& summary);

[[nodiscard]] std::string describe(Holding holding);

} // namespace cppl::resource::models
