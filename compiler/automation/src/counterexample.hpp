#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/readable.hpp"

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
// A goal over a few integers and modeled floats is first evaluated at every
// combination of a fixed set of candidate values, outermost first. Any other
// goal, and one that holds at all of those, is searched through what its
// premises and its conclusion read: an observation of a variable - the variable
// itself, a member, an element - is given a value only where one of them needs
// it, and premises that state an equation give their own. Operations on values
// are evaluated with the kernel's own normalizer. Values are reported only
// where every premise evaluates to true and the conclusion to false: a part that
// cannot be evaluated - a quantifier over too many values, an operation that
// does not normalize to a literal, a search that runs out of budget - makes the
// whole goal unknown, never false.

// The work one search may do. Every bound is a count, so the same goal costs
// the same on every machine and the result never depends on timing.
struct CounterexampleLimits {
    // Combinations of candidate values evaluated, at most.
    std::size_t max_assignments = 50000;
    // Variables quantified on the way to a conclusion. A goal with more is not
    // searched, and one with more than the second is not searched by
    // combinations.
    std::size_t max_binders = 128;
    std::size_t max_enumerated_binders = 32;
    // Candidate values one variable or observation is given, at most. The
    // combinations are trimmed further, to `max_assignments`.
    std::size_t max_candidates = 64;
    // Choices the search through premises makes each time it widens, and
    // solutions of their linear part it asks for. A goal with several
    // conclusions shares both among them.
    std::size_t max_nodes = 768;
    std::size_t max_solutions = 16;
    // Operations normalized and terms visited by the combinations. The search
    // through premises has a quarter of both.
    std::size_t max_normalizations = 2000000;
    std::size_t max_steps = 8000000;
    // Steps one normalization of an operation on values may take.
    std::uint64_t steps_per_normalization = 4096;
    // Nesting of connectives and terms evaluated before the goal is unknown.
    std::size_t max_depth = 1024;
};

// One quantified variable of a refuted goal, or an observation of one, and the
// value it was given.
struct Assignment {
    // The variable's source name, or "binder N" (outermost is 1) when the
    // obligation does not carry one, then what is observed of it.
    std::string name;
    kernel::Type type;
    // An integer value, or the canonical IEEE interchange bits of a float.
    kernel::Wide value = 0;

    [[nodiscard]] std::string displayed_value() const;
};

struct Counterexample {
    std::vector<Assignment> assignments; // outermost first
    // Whether the goal is false there only where no set or map holds a key that
    // no assignment gives it.
    bool closed = false;
};

// Values of the goal's variables at which it is definitely false, or nothing.
// A variable the goal is false whatever the value of may be left out. `names`
// are the source names of the variables, outermost first, as far as the
// obligation knows them; an empty or missing name is reported by its position.
// `observations` is how the source writes a part of a value.
[[nodiscard]] std::optional<Counterexample> find_counterexample(const kernel::Context& context,
                                                                const kernel::Proposition& goal,
                                                                const std::vector<std::string>& names,
                                                                const CounterexampleLimits& limits = {},
                                                                const obligations::Observations& observations = {});

// "the goal is false when x = 2147483647, y = 1"
[[nodiscard]] std::string describe(const Counterexample& counterexample);

} // namespace cppl::automation
