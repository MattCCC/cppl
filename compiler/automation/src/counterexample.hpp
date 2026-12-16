#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::automation {

// A search for values at which a goal the kernel did not accept is false.
//
// It is a diagnostic aid and nothing else. What it finds is never evidence,
// never reaches the kernel, and never changes a verdict: an obligation it
// refutes is as UNRESOLVED as one it does not, and finding nothing establishes
// nothing (SPEC.md CEX-001, CEX-002; TRUST.md 6). It is outside the logical TCB
// because nothing it returns is believed by anything that decides a claim.
//
// Only goals quantified over integers or modeled floats are searched.
// Each is given a fixed set of candidate values, the goal is instantiated at
// every combination of them, outermost first, and the closed proposition is
// evaluated with the kernel's own normalizer. A value is reported only where
// that evaluation is definitely false: a part it cannot evaluate - a nested
// quantifier, a term that does not normalize to a literal, a normalization
// that runs out of budget - makes the whole proposition unknown at that
// combination, never false.

// The work one search may do. Every bound is a count, so the same goal costs
// the same on every machine and the result never depends on timing.
struct CounterexampleLimits {
    // Combinations of candidate values evaluated, at most.
    std::size_t max_assignments = 50000;
    // Leading quantifiers searched. A goal with more is not searched.
    std::size_t max_binders = 32;
    // Candidate values one quantifier is given before the combinations are
    // trimmed to `max_assignments`.
    std::size_t max_candidates = 64;
    // Normalizations of an equality's side, over the whole search.
    std::size_t max_normalizations = 400000;
    // Steps one normalization may take.
    std::uint64_t steps_per_normalization = 4096;
    // Nesting of connectives evaluated before the proposition is unknown.
    std::size_t max_depth = 1024;
};

// One quantified variable of a refuted goal and the value it was given.
struct Assignment {
    // The source name, or "binder N" (outermost is 1) when the obligation does
    // not carry one.
    std::string name;
    kernel::Type type;
    // An integer value, or the canonical IEEE interchange bits of a float.
    kernel::Wide value = 0;

    [[nodiscard]] std::string displayed_value() const;
};

struct Counterexample {
    std::vector<Assignment> assignments; // outermost first
};

// Values of the goal's leading quantifiers at which it is definitely false, or
// nothing. `names` are the source names of those quantifiers, outermost first,
// as far as the obligation knows them; an empty or missing name is reported by
// its position.
[[nodiscard]] std::optional<Counterexample> find_counterexample(const kernel::Context& context,
                                                                const kernel::Proposition& goal,
                                                                const std::vector<std::string>& names,
                                                                const CounterexampleLimits& limits = {});

// "the goal is false when x = 2147483647, y = 1"
[[nodiscard]] std::string describe(const Counterexample& counterexample);

} // namespace cppl::automation
