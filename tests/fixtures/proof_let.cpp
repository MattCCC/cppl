// Forward reasoning in proof bodies (RFC 0024).
//
// `let h : P = e;` and `let h : P = { ... }` state an intermediate proposition,
// prove it, and name it for what follows. Each law below needs the fact it
// names to rewrite a goal that the lemma's own conclusion does not match, so
// none of them closes without one. The evidence is an implication introduction
// eliminated at the proof of `P`: the kernel checks both.

#include <iostream>

pure unsigned identity(unsigned x) {
    return x;
}

law identity_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

proof identity_at_zero_holds(unsigned x)
    proves (identity_at_zero(x))
{
    assume h : x == 0u;
    rewrite h;
    refl;
}

// A body that applies a lemma and discharges its premise, then one use of
// what it established, inside a conjunction the lemma never mentions.
law successor_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) + 1u == 1u && identity(x) + 2u == 2u);

proof successor_at_zero_holds(unsigned x)
    proves (successor_at_zero(x))
{
    assume h : x == 0u;
    let z : identity(x) == 0u = {
        apply identity_at_zero_holds(x);
        exact h;
    }
    rewrite z;
    refl;
}

// Evidence instantiated at an argument and named, then applied in a body.
law twice_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(identity(x)) == 0u);

proof twice_at_zero_holds(unsigned x)
    proves (twice_at_zero(x))
{
    assume h : x == 0u;
    let inner : x == 0u ==> identity(x) == 0u = identity_at_zero_holds(x);
    let z : identity(x) == 0u = {
        apply inner;
        exact h;
    }
    rewrite z;
    refl;
}

// A `let` nested in the body of another.
law sum_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) + identity(x) == 0u);

proof sum_at_zero_holds(unsigned x)
    proves (sum_at_zero(x))
{
    assume h : x == 0u;
    let z : identity(x) == 0u = {
        let w : x == 0u ==> identity(x) == 0u = identity_at_zero_holds(x);
        apply w;
        exact h;
    }
    rewrite z;
    refl;
}

// A quantified proposition, proven once and instantiated where it is used.
law identity_everywhere(unsigned x)
    proves (identity(x) == x)
{
    let every : forall (unsigned y) { identity(y) == y } = {
        refl;
    }
    exact every(x);
}

// Evidence from a trusted law: the claim is relative to it, and the trust
// report says so.
trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law rests_on_a_trusted_law(unsigned x)
    proves (identity(x) + 0u == x + 0u)
{
    let e : identity(x) == x = identity_fixed(x);
    rewrite e;
    refl;
}

int main() {
    std::cout << identity(41u) << "\n";
    return 0;
}
