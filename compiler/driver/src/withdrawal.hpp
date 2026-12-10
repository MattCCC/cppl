#pragma once

#include "cppl/driver/options.hpp"

namespace cppl::driver::detail {

// Removes every artifact `options` asks a compile to write: the verification
// interface, the trust report and the proof evidence. A compile that fails
// calls it, so it leaves none of them, and no file an earlier compile wrote is
// left behind claiming this one verified (SPEC.md TUBOUND-005, TRUST.md 36.2,
// "Independent rechecking").
void withdraw_artifacts(const Options& options);

} // namespace cppl::driver::detail
