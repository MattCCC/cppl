// Names the law of `steps.hpp` as evidence, and proves it nowhere: what stands
// for the law here is the proof `prover.cpp` recorded (SPEC.md LAW-003).
#include "steps.hpp"

proof constant_here(unsigned k, unsigned n, unsigned other)
    proves ((forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) }) ==>
            scaled_oblong(k, n) == scaled_oblong(k, other * other))
{
    exact constant_from_steps(k, n, other);
}
