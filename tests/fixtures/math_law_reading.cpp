// SCHEMA-008. Which Laws are mathematical: besides the forms that only a
// mathematical Law has, the written proof decides. A Law whose proof names an
// earlier Law that is proven as a mathematical one is a mathematical Law
// itself, wherever in the proof the name stands. Any other Law over domains
// keeps its C++ reading. Every Law here is proven and none is assumed.
law same(@Type T, T a)
    proves (a == a);

law both_same(@Type T, @Type U, T a, U b)
    proves (a == a && b == b);

law halves(@Z a)
    proves (truncDiv(a, @Z(2)) * @Z(2) + truncMod(a, @Z(2)) == a);

law plus_zero(@Z a)
    proves (a + 0 == a);

// A type is an argument of a mathematical Law alone.
law at_collections(@Seq<@Z> q, @Set<@Z> e, @Map<@Z, @N> m)
    proves (true)
{
    let a = same(@Seq<@Z>, q);
    let b = same(@Set<@Z>, e);
    let c = same(@Map<@Z, @N>, m);
}

law at_nested(@Seq<@Seq<@Z>> q)
    proves (size(q) == size(q))
{
    let a = same(@Seq<@Seq<@Z>>, q);
    let b = same(@N, size(q));
    exact b;
}

law at_scalars(@Z x, bool b)
    proves (x == x)
{
    let c = both_same(@Z, bool, x, b);
    let d = same(bool, b);
}

@inductive Light {
    Stop;
    Go;
}

law at_light(@N n)
    proves (n == n)
{
    let a = same(Light, Stop);
    let b = same(@N, n);
    exact b;
}

// The name of a Law with a scalar certificate, without any type.
law from_scalar(@Z x)
    proves (truncDiv(x, @Z(2)) * @Z(2) == x - truncMod(x, @Z(2)));

law by_scalar(@Z x, @Z y)
    expects (x == y)
    proves (y == x)
{
    let e = halves(x);
    let f = from_scalar(y);
}

// One Law is mathematical because of the other, by one statement or several.
law then_one(@Z x, @Z y)
    expects (x == y)
    proves (y == x)
{
    exact by_scalar(x, y);
}

law then_more(@Z x, @Z y)
    expects (x == y)
    proves (y + @Z(1) == x + @Z(1))
{
    let e : y == x = by_scalar(x, y);
    rewrite e;
    refl;
}

// The name stands in the proof of a binding and in an arm.
law in_binding(@Z x)
    proves (x == x)
{
    let a : x == x = {
        let b = same(@Z, x);
        exact b;
    }
    exact a;
}

law in_arm(@N n)
    proves (n + @N(0) == n)
{
    induction n {
        zero => {
        }

        successor(k) => {
            assume ih : k + @N(0) == k;
            let e = same(@N, k);
        }
    }
}

// Truth values alone, and a Law that is itself read as C++ beside the other.
law of_truths(bool a, bool b)
    proves (a == a)
{
    let e = both_same(bool, bool, a, b);
    refl;
}

law with_concrete(@Z x)
    proves (x + @Z(0) == x)
{
    let e = same(@Z, x);
    exact plus_zero(x);
}

// The proof of each Law below names evidence that the C++ reading holds, so the
// Law keeps that reading, with the numerals of C++. First, a Law that is read
// as C++ itself.
law stays(@Z x)
    proves (x + 0 == x)
{
    let e : x + 0 == x = plus_zero(x);
    exact e;
}

// The name is that of a binding, in the proof and in an arm.
law bound_name(@Z x)
    proves (x + 0 == x)
{
    let same : x + 0 == x = plus_zero(x);
    exact same;
}

law bound_in_arm(@N n)
    proves (n + 0 == n)
{
    induction n {
        zero => {
            refl;
        }

        successor(k) => {
            assume same : k + 0 == k;
            let again : k + 0 == k = same;
            refl;
        }
    }
}

// The name is that of a proof in a nearer scope.
namespace nearer {
proof same(@Z x)
    proves (x + 0 == x)
{
    exact plus_zero(x);
}

law by_proof(@Z x)
    proves (x + 0 == x)
{
    let e : x + 0 == x = same(x);
    exact e;
}
} // namespace nearer

// The Law is mathematical by its list of premises and is proven through its
// concrete form, which the C++ reading holds.
law chained(@Z a, @Z b, @Z c)
    expects (a <= b, b <= c)
    proves (a <= c);

law through(@Z a, @Z b)
    expects (a <= b)
    proves (a <= b + 0)
{
    assume h : a <= b;
    let e : b <= b + 0 = {
        rewrite plus_zero(b);
        refl;
    }
    let r : a <= b + 0 = chained(a, b, b + 0);
    exact r;
}
