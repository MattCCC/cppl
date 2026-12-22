// An ordinary law named as the evidence of a proof statement (SPEC.md LAW-002,
// LAW-003, PROOFSRC-005, TRUSTED-006).
//
// A law is named like a proof, for the evidence it has in this unit: a proof
// written for it, before or after the statement, or what automation finds. What
// that evidence rests on, the proof naming the law rests on too.
// `tests/e2e/named_laws.sh` checks what is reported of each claim here, and
// `negative/named_laws.sh` what is refused.
#include <cstdio>

inline pure unsigned reading(unsigned x) {
    return x;
}

pure unsigned padded(unsigned x) {
    return x + 0u;
}

// False, so whatever is derived from it is proven only relative to it.
trusted law calibrated(unsigned x)
    proves (reading(x) == 7u);

// --- Laws automation proves --------------------------------------------------

law padding_keeps(unsigned x)
    proves (padded(x) == x);

law after_three(unsigned x)
    expects (x == 3u)
    proves (padded(x) + 1u == 4u);

proof kept_here(unsigned y)
    proves (padded(y) == y)
{
    exact padding_keeps(y);
}

proof kept_twice(unsigned y)
    proves (padded(padded(y)) == y)
{
    rewrite padding_keeps(padded(y));
    exact padding_keeps(y);
}

// Applying a law leaves its premise to prove.
proof after_three_applied(unsigned y)
    proves (y == 3u ==> padded(y) + 1u == 4u)
{
    assume is_three : y == 3u;
    apply after_three(y);
    exact is_three;
}

// --- A law proven relative to a trusted one ----------------------------------

law reads_seven(unsigned x)
    proves (reading(x) == 7u);

// Written before the proof of the law it names.
proof seven_here(unsigned y)
    proves (reading(y) == 7u)
{
    let seven : reading(y) == 7u = reads_seven(y);
    exact seven;
}

proof reads_seven_as_calibrated(unsigned x)
    proves (reads_seven(x))
{
    exact calibrated(x);
}

// An instance of a law, from the law itself.
proof seven_at_five()
    proves (reads_seven(5u))
{
    exact reads_seven(5u);
}

// What contradicts the case rests on `calibrated`, through the law.
proof anything_at_three(unsigned x)
    proves (x == 4u)
{
    contradiction reads_seven(3u);
}

proof three_is_seven()
    proves (reading(3u) == 7u)
{
    exact reads_seven(3u);
}

// The path is ruled out by a proof that names the law, so the contract rests on
// `calibrated` too.
verified unsigned never_nine(unsigned x)
    expects (x < 10u)
    ensures (result != 9u)
{
    if (x == 9u) {
        contradiction three_is_seven;
    }
    return x;
}

int main() {
    std::printf("%u\n", never_nine(5u) + padded(2u));
}
