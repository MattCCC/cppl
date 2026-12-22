// SPEC: PROOF-019 PROOF-017 PROOF-013 INDUCT-005
// Value bindings. `let s : D = init;`, `D` a mathematical type, names the term
// `init` for the statements after it in its block: each of them reads `s` as
// `init`. The binding states nothing, adds no step and is erased with the
// proof. Every proof here reads what its bindings name, and each refusal has a
// twin in `fixtures/negative/value_binding_*.cpp`.

#include <iostream>

pure unsigned identity(unsigned x) {
    return x;
}

// A value read by the proposition of a later binding, proven by a body.
law shifted(@Z a, @Z b)
    expects (a == b)
    proves (a + 1 == b + 1);

proof shifted_holds(@Z a, @Z b)
    proves (shifted(a, b))
{
    assume same : a == b;
    let next : @Z = b + 1;
    let moved : a + 1 == next = {
        rewrite same;
        refl;
    }
    exact moved;
}

// A value read by a written proposition proven by a Law with a premise, and a
// value used as the argument of an inferred binding.
law step_up(@Z x, @Z y)
    expects (x < y)
    proves (x + 1 <= y);

proof step_up_named(@Z x, @Z y)
    proves (x < y ==> x + 1 <= y)
{
    assume lower : x < y;
    let above : @Z = x + 1;
    let fits : above <= y = step_up(x, y);
    exact fits;
}

proof step_up_at_value(@Z x, @Z y)
    proves (x < y ==> x + 1 <= y)
{
    assume lower : x < y;
    let low : @Z = x;
    let fits = step_up(low, y);
    exact fits;
}

// One value written in terms of another.
proof chained(@Z a)
    proves (a + 2 == a + 2)
{
    let b : @Z = a + 1;
    let c : @Z = b + 1;
    let same : c == a + 2 = {
        refl;
    }
    exact same;
}

// A value bound in the body of a binding is out of scope after it: the value
// read after the body is the one bound there.
proof scoped_values(@Z a)
    proves (a + 3 == a + 3)
{
    let first : a + 1 == a + 1 = {
        let inner : @Z = a + 7;
        refl;
    }
    let outer : @Z = a + 3;
    let same : outer == a + 3 = {
        refl;
    }
    exact same;
}

// A value in the successor arm of an induction, written with the predecessor.
law constant_on_naturals(@N k, @N n)
    expects (forall (@N m) { k * (m + 1) == k * m })
    proves (k * n == 0);

proof by_steps(@N k, @N n)
    proves (constant_on_naturals(k, n))
{
    assume steps : forall (@N m) { k * (m + 1) == k * m };
    induction n {
        zero => {
            refl;
        }

        successor(pred) => {
            let previous : @N = k * pred;
            assume hypothesis : previous == 0;
            rewrite steps(pred);
            exact hypothesis;
        }
    }
}

// A quantifier binding the name of a value binding binds its own variable:
// the value is not captured.
proof shadowed(@Z a)
    proves ((forall (@Z s) { s + 0 == s }) ==> a + 0 == a)
{
    assume all : forall (@Z s) { s + 0 == s };
    let s : @Z = a + 1;
    let every : forall (@Z s) { s + 0 == s } = all;
    exact every(a);
}

// Values of collection type, an element read through them, and a value whose
// definedness is owed where it is read: after the premise that gives it.
law same_element(@Seq<int> s, @N i)
    expects (i < size(s))
    proves (at(s, i) == at(s, i));

proof element_named(@Seq<int> s, @N i)
    proves (i < size(s) ==> at(s, i) == at(s, i))
{
    assume bound : i < size(s);
    let t : @Seq<int> = s;
    let j : @N = i;
    let same = same_element(t, j);
    exact same;
}

proof quotient_named(@Z a, @Z b)
    proves (b != 0 ==> a / b == a / b)
{
    assume nonzero : b != 0;
    let q : @Z = a / b;
    let same : q == a / b = {
        refl;
    }
    exact same;
}

// In a Law's own body, inside the body of a binding, with a C++ value.
law identity_twice(unsigned x)
    proves (identity(identity(x)) == x)
{
    let inner : identity(x) == x = {
        let once : @Z = @Z(identity(x));
        refl;
    }
    rewrite inner;
    refl;
}

int main() {
    std::cout << identity(41u) << "\n";
    return 0;
}
