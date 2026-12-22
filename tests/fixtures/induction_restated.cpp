// SPEC: INDUCT-001 to INDUCT-005, PROOF-008, TRUSTED-006.
// Induction over a variable a statement or an enclosing arm already introduced.
// The goal is stated again of every value of the subject, with the premises that
// mention it, so each arm supposes them of the value it proves. A premise about
// other variables alone keeps standing under the name it was given.
#include <cstdio>

pure unsigned add(unsigned x, unsigned y) {
    return x + y;
}

pure unsigned scaled_square(unsigned k, unsigned m) {
    return k * m * m;
}

law small_double(unsigned x)
    expects (x < 100u)
    proves (add(x, x) < 200u);

proof small_double_after_assume(unsigned x)
    proves (small_double(x))
{
    assume small : x < 100u;
    induction x;
}

law constant_from_steps(unsigned k, unsigned n)
    expects (forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) })
    proves (scaled_square(k, n) == scaled_square(k, 0u));

proof constant_from_steps_after_assume(unsigned k, unsigned n)
    proves (constant_from_steps(k, n))
{
    assume steps : forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) };
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            assume hypothesis : scaled_square(k, pred) == scaled_square(k, 0u);
            rewrite steps(pred);
            exact hypothesis;
        }
    }
}

// A premise that mentions the subject is named again in the arm, at the value the
// arm proves, and the hypothesis supposes it of the predecessor.
proof before_the_last(unsigned x)
    proves (x < 4294967295u ==> x + 1u < 11u ==> x < 11u)
{
    induction x;
}

law constant_while_small(unsigned k, unsigned n)
    expects (forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) })
    proves (n < 11u ==> scaled_square(k, n) == scaled_square(k, 0u));

proof constant_while_small_after_assume(unsigned k, unsigned n)
    proves (constant_while_small(k, n))
{
    assume steps : forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) };
    assume small : n < 11u;
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            assume below : pred < 4294967295u;
            assume hypothesis : pred < 11u ==> scaled_square(k, pred) == scaled_square(k, 0u);
            assume small : pred + 1u < 11u;
            rewrite steps(pred);
            apply hypothesis;
            apply before_the_last(pred);
            exact below;
            exact small;
        }
    }
}

// A parameter after the subject is quantified again with its own premise.
law product_at_few(unsigned n, unsigned k)
    expects (k < 10u)
    proves (scaled_square(k, n) == k * n * n);

proof product_at_few_after_assume(unsigned n, unsigned k)
    proves (product_at_few(n, k))
{
    assume few : k < 10u;
    induction n {
        zero => {
            assume few : k < 10u;
            refl;
        }

        successor(pred) => {
            assume hypothesis : forall (unsigned j) { j < 10u ==> scaled_square(j, pred) == j * pred * pred };
            assume few : k < 10u;
            refl;
        }
    }
}

// The predecessor a successor arm binds is a variable like any other.
law zero_add(unsigned n)
    proves (add(0u, n) == n);

proof zero_add_twice(unsigned n)
    proves (zero_add(n))
{
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            induction pred {
                zero => {
                    refl;
                }

                successor(before) => {
                    assume below : before + 1u < 4294967295u;
                    assume hypothesis : add(0u, before + 1u) == before + 1u;
                    refl;
                }
            }
        }
    }
}

law add_zero(unsigned n)
    proves (add(n, 0u) == n);

proof add_zero_twice(unsigned n)
    proves (add_zero(n))
{
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            let same : add(0u, pred) == pred = {
                induction pred;
            }
            refl;
        }
    }
}

// The natural principle's guard is among the premises stated again.
law natural_offset(@N n, @N m)
    expects (n < 10)
    proves (n + m < m + 10);

proof natural_offset_after_assume(@N n, @N m)
    proves (natural_offset(n, m))
{
    assume small : n < 10;
    induction n;
}

// A trusted law stands outside everything stated again.
trusted law first_step(unsigned k)
    proves (scaled_square(k, 1u) == scaled_square(k, 0u));

law first_step_beside(unsigned k, unsigned n)
    expects (n < 5u)
    proves (scaled_square(k, 1u) == scaled_square(k, 0u));

proof first_step_beside_after_assume(unsigned k, unsigned n)
    proves (first_step_beside(k, n))
{
    assume small : n < 5u;
    induction n {
        zero => {
            assume small : 0u < 5u;
            exact first_step(k);
        }

        successor(pred) => {
            assume small : pred + 1u < 5u;
            exact first_step(k);
        }
    }
}

int main() {
    std::printf("%u %u\n", add(2u, 3u), scaled_square(2u, 3u));
}
