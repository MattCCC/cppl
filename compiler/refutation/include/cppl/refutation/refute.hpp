#pragma once

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>
#include <vector>

namespace cppl::refutation {

// A certificate that `system` has no integer solution, or nothing.
//
// Fourier-Motzkin elimination over the rationals finds the contradictions; the
// disjunctions of the system, and the wrap multiples of its arithmetic, are
// split case by case until each case has one.
//
// This is search, so what it returns is a suggestion. A consumer places it in a
// proof term and the kernel checks it against the system the kernel states for
// itself; a wrong certificate is rejected there, never believed here. Nothing
// returned does not mean the system is satisfiable: the search is bounded, and
// running out of budget looks the same as finding no refutation. No caller may
// read that absence as a fact about the system.
[[nodiscard]] std::optional<kernel::ArithmeticCertificate> refute(const kernel::ArithmeticSystem& system);

struct Outcome {
    std::optional<kernel::ArithmeticCertificate> certificate;
    // An integer for each variable of the system, checked against every row,
    // where the search ended at one. Only this, never a missing certificate,
    // says that no certificate exists, for the system or for one with fewer
    // constraints.
    std::optional<std::vector<kernel::Wide>> solution;
};

// What `refute` finds, and whether it found a solution instead.
[[nodiscard]] Outcome examine(const kernel::ArithmeticSystem& system);

} // namespace cppl::refutation
