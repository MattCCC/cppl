// A value written before an induction that reads its subject is out of scope
// in its arms (SPEC.md PROOF-019, 21.4). Accepted twin:
// fixtures/value_bindings.cpp.

law constant_on_naturals(@N k, @N n)
    expects (forall (@N m) { k * (m + 1) == k * m })
    proves (k * n == 0);

proof by_steps(@N k, @N n)
    proves (constant_on_naturals(k, n))
{
    assume steps : forall (@N m) { k * (m + 1) == k * m };
    let all : @N = k * n;
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            assume hypothesis : all == 0;
            rewrite steps(pred);
            exact hypothesis;
        }
    }
}

int main() {
    return 0;
}
