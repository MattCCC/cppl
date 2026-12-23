// SPEC: PROOF-017 PROOF-018 PROOF-012 PROOF-016 INDUCT-005
// Proof bindings. `let h : P = e;` and `let h : P = { ... }`
// establish a written proposition; `let h = e;` binds the one `e`
// establishes at its arguments, computed from the evidence and then checked
// exactly as a stated one is. Every proof here needs what its bindings name,
// and each has a refused twin in `fixtures/negative/proof_binding_*.cpp`.

#include <iostream>

// `proof` stays an ordinary C++ name outside the statements of a proof body.
struct proof {
    unsigned value;
};

const proof recorded{40u};

unsigned bump(unsigned proof) {
    return proof + 1u;
}

pure unsigned identity(unsigned x) {
    return x;
}

pure unsigned scaled_square(unsigned k, unsigned m) {
    return k * m * m;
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

// From a proof declaration at an argument: the implication it states, then
// applied in a body that proves a stated proposition.
law twice_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(identity(x)) == 0u);

proof twice_at_zero_holds(unsigned x)
    proves (twice_at_zero(x))
{
    assume h : x == 0u;
    let inner = identity_at_zero_holds(x);
    let z : identity(x) == 0u = {
        apply inner;
        exact h;
    }
    rewrite z;
    refl;
}

// From a Law with a premise: its conclusion, the premise established where
// the binding stands.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof stepped(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let s = step(x);
    exact s;
}

// From a Law whose proof is its own body, as from any Law: its conclusion at
// an argument, and at none its whole statement, the premise still in front.
law step_by_body(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u)
{
    exact step(x);
}

proof stepped_by_body(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let s = step_by_body(x);
    exact s;
}

proof stepped_everywhere(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let every = step_by_body;
    exact every(x);
}

// From a Law without a premise at no argument: a C++ condition stated for
// every value of the parameters is a proposition as well.
law bounded_by_itself(unsigned x)
    proves (x <= x);

proof bounded_everywhere(unsigned x)
    proves (x + 1u <= x + 1u)
{
    let every = bounded_by_itself;
    exact every(x + 1u);
}

// From a quantified premise at an argument, and from a binding of a premise.
proof instantiated_premise(unsigned k)
    proves ((forall (unsigned y) { y < 4u ==> y * k <= 3u * k }) ==> 2u * k <= 3u * k)
{
    assume scaled : forall (unsigned y) { y < 4u ==> y * k <= 3u * k };
    let general = scaled;
    let two = general(2u);
    exact two;
}

// From a premise quantified twice, instantiated one binder at a time.
proof commuted(unsigned k)
    proves ((forall (unsigned a, unsigned b) { a + b == b + a }) ==> k + 1u == 1u + k)
{
    assume commutes : forall (unsigned a, unsigned b) { a + b == b + a };
    let at_k = commutes(k);
    let here = at_k(1u);
    exact here;
}

// From a stated quantified binding, then at an argument.
law identity_everywhere(unsigned x)
    proves (identity(x) == x)
{
    let every : forall (unsigned y) { identity(y) == y } = {
        refl;
    }
    let here = every(x);
    exact here;
}

// From a proof named through its namespace.
namespace lemmas {
proof identity_kept(unsigned x)
    proves (identity(x) == x)
{
    refl;
}
} // namespace lemmas

law qualified(unsigned x)
    proves (identity(x) + 0u == x + 0u)
{
    let e = lemmas::identity_kept(x);
    rewrite e;
    refl;
}

// From a trusted Law: the claim rests on it, and the trust report says so.
trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law rests_on_a_trusted_law(unsigned x)
    proves (identity(x) + 1u == x + 1u)
{
    let e = identity_fixed(x);
    rewrite e;
    refl;
}

// From a trusted Law at a term that is no parameter of this Law.
law shifted_fixed(unsigned x)
    proves (identity(x + 1u) == x + 1u)
{
    let e = identity_fixed(x + 1u);
    exact e;
}

// In the arms of an induction: a premise bound outside it, instantiated in
// the zero arm and in the successor arm.
proof constant_from_steps(unsigned k, unsigned n)
    proves ((forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) }) ==>
            scaled_square(k, n) == scaled_square(k, 0u))
{
    assume steps : forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) };
    induction n {
        zero => {
            let first = steps(0u);
            refl;
        }

        successor(pred) => {
            assume hypothesis : scaled_square(k, pred) == scaled_square(k, 0u);
            let next = steps(pred);
            rewrite next;
            exact hypothesis;
        }
    }
}

// In the arms of a case split, a binding of each arm's own premise.
enum class One : unsigned { one = 1u, alias = one };

proof choose_one(One s)
    proves (Eq<bool>(s == One::one, static_cast<unsigned>(s) == 1u))
{
    cases s {
        One::alias => {
            assume here : s == One::one;
            let again = here;
            rewrite again;
            refl;
        }

        unnamed(value) => {
            assume other : value != 1u;
            let again = other;
            rewrite again;
            refl;
        }
    }
}

// A stated proposition holding `<==>`, `>` and `>>`.
trusted law same_sides(unsigned x)
    proves ((x > 1u) <==> (x > 1u));

law same_comparison(unsigned x)
    proves ((x > 1u) <==> (x > 1u))
{
    let same : (x > 1u) <==> (x > 1u) = same_sides(x);
    exact same;
}

law same_shift(unsigned x)
    proves ((x >> 1u) == (x >> 1u))
{
    let same : (x >> 1u) == (x >> 1u) = {
        refl;
    }
    exact same;
}

int main() {
    std::cout << bump(recorded.value) + identity(0u) << "\n";
    return 0;
}
