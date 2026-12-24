// SPEC: INDUCT-001, INTERACT-026
// Induction over machine numbers stops at the greatest one, and the hypothesis
// speaks of the predecessor alone.

pure unsigned add(unsigned x, unsigned y) {
    return x + y;
}

proof true_right_zero(unsigned x)
    proves (add(x, 0u) == x)
{
    induction x;
}

proof false_wrong_base(unsigned x)
    proves (add(x, 1u) == x)
{
    induction x;
}

// Holds for every number but the greatest, where the step would wrap.
proof false_at_the_greatest(unsigned x)
    proves (x < x + 1u)
{
    induction x;
}

proof false_successor_case_without_the_hypothesis(unsigned n)
    proves (n % 2u == 0u)
{
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            refl;
        }
    }
}

proof false_hypothesis_of_the_successor(unsigned n)
    proves (n == 0u)
{
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            assume hypothesis : pred + 1u == 0u;
            exact hypothesis;
        }
    }
}

proof false_missing_base(unsigned n)
    proves (n != 0u)
{
    induction n {
        successor(pred) => {
            refl;
        }
    }
}

proof true_commutes(unsigned a, unsigned b)
    proves (add(a, b) == add(b, a))
{
    induction a {
        zero => {
            refl;
        }

        successor(p) => {
            refl;
        }
    }
}

proof true_narrow_subject(unsigned char c)
    proves (static_cast<unsigned>(c) < 256u)
{
    induction c;
}

proof false_narrow_subject(unsigned char c)
    proves (static_cast<unsigned>(c) < 255u)
{
    induction c;
}
