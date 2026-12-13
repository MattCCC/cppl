#pragma once

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"

#include <cstdint>
#include <functional>
#include <span>

namespace cppl::testing {

// Observe the decoded certificate and any solver proposal on the very system
// the fuzz target checked. The observer never supplies a verdict.
using CertificateObserver =
    std::function<void(const kernel::ArithmeticSystem&, const kernel::ArithmeticCertificate&, bool)>;
void exercise_certificate(std::span<const std::uint8_t> bytes, const CertificateObserver& observe);

} // namespace cppl::testing
