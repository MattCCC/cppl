// The unit that proves the law of `steps.hpp`.
#include "steps.hpp"

proof constant_from_zero(unsigned k, unsigned n)
    proves ((forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) }) ==>
            scaled_oblong(k, n) == scaled_oblong(k, 0u))
{
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            assume steps : forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) };
            assume hypothesis : (forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) }) ==>
            scaled_oblong(k, pred) == scaled_oblong(k, 0u);
            rewrite steps(pred);
            apply hypothesis;
            exact steps;
        }
    }
}

proof constant_from_steps_by_induction(unsigned k, unsigned n, unsigned other)
    proves (constant_from_steps(k, n, other))
{
    assume steps : forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) };
    rewrite constant_from_zero(k, n);
    rewrite constant_from_zero(k, other * other);
    refl;
}

unsigned proven_here() {
    return scaled_oblong(2u, 3u);
}
