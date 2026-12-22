// SPEC: PROOF-012 PROOF-016 PROOFSRC-005
// `exact` with evidence that states the goal behind premises. Each premise is
// established where the statement stands, as a `let` establishes it, and the
// kernel checks the evidence for it; none becomes a goal of its own. Every proof
// here has a refused twin in `fixtures/negative/exact_premise_*.cpp`.
#include <cstdio>

pure unsigned upper(unsigned a, unsigned b) {
    if (a < b)
        return b;
    return a;
}

pure unsigned lower(unsigned a, unsigned b) {
    return a < b ? a : b;
}

pure unsigned clamp(unsigned x, unsigned lo, unsigned hi) {
    return upper(lo, lower(x, hi));
}

law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

// The premise is named in scope.
proof named_premise(unsigned x)
    proves (x < 10u ==> x + 1u <= 10u)
{
    assume small : x < 10u;
    exact step(x);
}

// The premise follows from the premises standing here.
proof derived_premise(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume smaller : x < 5u;
    exact step(x);
}

// Each premise of a law with several, in order.
law between(unsigned x, unsigned lo, unsigned hi)
    expects (lo <= x && x <= hi)
    proves (clamp(x, lo, hi) == x);

law within(unsigned x, unsigned lo, unsigned hi)
    expects (lo <= hi)
    proves (lo <= clamp(x, lo, hi) && clamp(x, lo, hi) <= hi);

// `apply` leaves the premise of `between` as the goal, and `exact` closes it
// with `within`, whose own premise stands in scope.
proof clamp_settles(unsigned x, unsigned lo, unsigned hi)
    proves (lo <= hi ==> clamp(clamp(x, lo, hi), lo, hi) == clamp(x, lo, hi))
{
    assume ordered : lo <= hi;
    apply between(clamp(x, lo, hi), lo, hi);
    exact within(x, lo, hi);
}

// A premise assumed as a quantified implication, instantiated and discharged.
proof instantiated_premise(unsigned k)
    proves ((forall (unsigned y) { y < 4u ==> y * k <= 3u * k }) ==> 2u * k <= 3u * k)
{
    assume scaled : forall (unsigned y) { y < 4u ==> y * k <= 3u * k };
    exact scaled(2u);
}

// An assumed implication whose premise stands in scope.
proof assumed_implication(unsigned x)
    proves ((x < 10u ==> x + 1u <= 10u) ==> x < 10u ==> x + 1u <= 10u)
{
    assume implied : x < 10u ==> x + 1u <= 10u;
    assume small : x < 10u;
    exact implied;
}

// A premise standing outside a `let` body is in scope inside it.
proof inside_let(unsigned x)
    proves (x < 10u ==> x + 1u <= 10u)
{
    assume small : x < 10u;
    let bound : x + 1u <= 10u = {
        exact step(x);
    }
    exact bound;
}

int main() {
    std::printf("%u\n", clamp(clamp(41u, 0u, 50u), 0u, 50u));
    return 0;
}
