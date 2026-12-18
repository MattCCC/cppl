#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

namespace cppl::obligations {

// Transport a proof between equalities, asking the kernel to check the
// definitional equality of each pair of endpoints independently (EQ-007).
[[nodiscard]] kernel::ProofTerm convert_equality(const kernel::Eq& from, const kernel::Eq& to,
                                                 kernel::ProofTerm evidence);

} // namespace cppl::obligations
