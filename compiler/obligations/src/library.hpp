#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "lowering.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <vector>

namespace cppl::obligations::detail {

// The trusted summary of the standard-library operation a library call makes
// (SPEC.md STDMODEL-013, RFC 0020 §6), stated at the kernel types of the call's
// own arguments and result.
//
// Every statement here is an assumption about the library, never a derivation:
// this is the one place the model says what `push_back` and the others do, and
// TRUST.md 28.1 lists it word for word. A call whose shape does not match what
// its operation is stated for is refused rather than given a guess.
[[nodiscard]] std::expected<LibrarySummary, Failure> library_summary(const vir::Call& call, const vir::Expr& site);

// What reading payload `projection` of `value`, a std::optional, std::variant or
// std::expected of the core type `type`, owes: that the value is in that
// payload's state, exactly as the summary of the read states it (TRUST.md
// TCB-LIB-012). Nothing where the model has no such payload.
[[nodiscard]] std::optional<kernel::Proposition> payload_state(source::RepresentationKind kind,
                                                               const kernel::Type& type, std::uint32_t projection,
                                                               kernel::Term value);

// The value a reading library operation other than a payload read has in a
// specification, as its summary states it: `o.value_or(x)`, `o == x` and
// `a == b`, over supported scalar payloads, of `arguments` at the core types
// `parameters`. Nothing where the operation is another, or the payload is.
[[nodiscard]] std::optional<kernel::Term> specified_value(const source::LibraryCall& library, const vir::Type& subject,
                                                          const std::vector<kernel::Type>& parameters,
                                                          const std::vector<kernel::Term>& arguments);

// Project a floating value_or/error_or only under the Boolean selection
// made by its consumer. The core has no conditional on floating values.
[[nodiscard]] std::optional<kernel::Term> fallback_guard(const source::LibraryCall& library,
                                                         const kernel::Type& subject, const kernel::Type& result,
                                                         const kernel::Term& object);

// The same total function of argument values in a clause and a call summary.
[[nodiscard]] std::optional<kernel::Term> computed_value(const source::LibraryCall& library,
                                                         const std::vector<kernel::Type>& parameters,
                                                         const std::vector<kernel::Term>& arguments,
                                                         const kernel::Type& result);

} // namespace cppl::obligations::detail
