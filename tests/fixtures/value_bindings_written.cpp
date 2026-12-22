// SPEC: PROOF-019
// The twin of `value_bindings.cpp` with every value binding taken out and its
// value written, parenthesized, where the name was read. `e2e/proof_bindings.sh`
// requires that both yield the same evidence up to positions: a value binding
// reaches the certificate only through the propositions that read it.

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
    let moved : a + 1 == (b + 1) = {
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
    let fits : (x + 1) <= y = step_up(x, y);
    exact fits;
}

proof step_up_at_value(@Z x, @Z y)
    proves (x < y ==> x + 1 <= y)
{
    assume lower : x < y;
    let fits = step_up((x), y);
    exact fits;
}

// One value written in terms of another.
proof chained(@Z a)
    proves (a + 2 == a + 2)
{
    let same : ((a + 1) + 1) == a + 2 = {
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
        refl;
    }
    let same : (a + 3) == a + 3 = {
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
            assume hypothesis : (k * pred) == 0;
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
    let same = same_element((s), (i));
    exact same;
}

proof quotient_named(@Z a, @Z b)
    proves (b != 0 ==> a / b == a / b)
{
    assume nonzero : b != 0;
    let same : (a / b) == a / b = {
        refl;
    }
    exact same;
}

// In a Law's own body, inside the body of a binding, with a C++ value.
law identity_twice(unsigned x)
    proves (identity(identity(x)) == x)
{
    let inner : identity(x) == x = {
        refl;
    }
    rewrite inner;
    refl;
}

int main() {
    std::cout << identity(41u) << "\n";
    return 0;
}
