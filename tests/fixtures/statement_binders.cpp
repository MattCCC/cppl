// SPEC: FORALL-001, PROOF-008, PROOF-009, PROOF-010, PROOF-011, PROOF-012,
// EQ-001, EQ-007, PROOFSRC-002
// A fresh binder in a statement is distinct from any binder of its goal.
pure unsigned id(unsigned x) {
    return x;
}

enum class One : unsigned { first = 1u };

proof split(One s)
    proves (Eq<One>(s, s))
{
    cases s {
        One::first => {
            assume h : static_cast<unsigned>(s) == id(1u);
            refl;
        }

        unnamed(k) => {
            assume t : k != id(1u);
            refl;
        }
    }
}

proof steps(unsigned a)
    proves (a == 0u ==> forall (unsigned i) { id(i) == i })
{
    assume h : a == 0u;
    refl;
}

proof lifted(unsigned a)
    proves (a == 0u ==> forall (unsigned i) { i == i })
{
    assume h : a == 0u;
    let fact : forall (unsigned i) { i == i } = steps(a);
    apply fact;
}

proof pointwise(unsigned x)
    proves (id(x) == x)
{
    refl;
}

proof rewrite_below(unsigned x)
    proves (Eq<unsigned>(x, x) && (forall (unsigned i) { id(42u) + i == 42u + i }))
{
    rewrite pointwise;
    refl;
}

proof by_assumption(unsigned a)
    proves (forall (unsigned i) { (forall (unsigned j) { j == a }) ==> a == a })
{
    assume h : forall (unsigned j) { j == a };
    refl;
}

proof rewrite_under_binders(unsigned x)
    proves (x == x && (forall (unsigned i) { forall (unsigned j) { id(x + 3u) + i + j == x + 3u + i + j } }))
{
    rewrite pointwise;
    refl;
}

proof induction_scope(unsigned n)
    proves (forall (unsigned x) { (forall(unsigned k) { k == k }) ==> x == x })
{
    induction n {
        zero => {
            assume h : forall(unsigned k) { k == k };
            refl;
        }

        successor(p) => {
            assume h : forall(unsigned k) { k == k };
            refl;
        }
    }
}

int main() {
    return id(5u) != 5u;
}
