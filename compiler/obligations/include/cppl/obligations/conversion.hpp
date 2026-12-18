#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <cstdint>
#include <optional>

namespace cppl::obligations {

// A candidate term may leave a binder only if it is independent of it.
[[nodiscard]] std::optional<kernel::Term> outside_binders(kernel::Term term, std::uint32_t binders);

// Transport a proof between equalities, asking the kernel to check the
// definitional equality of each pair of endpoints independently (EQ-007).
[[nodiscard]] kernel::ProofTerm convert_equality(const kernel::Eq& from, const kernel::Eq& to,
                                                 kernel::ProofTerm evidence);

} // namespace cppl::obligations
