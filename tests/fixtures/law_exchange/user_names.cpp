// Names the law of `steps.hpp` as evidence, and proves it nowhere: what stands
// for the law here is the proof `prover.cpp` recorded (SPEC.md LAW-003).
#include "steps.hpp"

proof constant_here(unsigned k, unsigned n)
    proves ((forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) }) ->
            scaled_square(k, n) == scaled_square(k, 0u))
{
    exact constant_from_steps(k, n);
}
