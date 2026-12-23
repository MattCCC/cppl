// SCHEMA-098, SCHEMA-099. The bodies of mathematical Laws cite Laws of the unit that are no
// typed claims: concrete Laws, whose operators may be partial and whose reads
// name no witness, and scalar Laws. Each cited Law keeps its own check, and its
// statement, read as a mathematical Law, is a claim of its own beside it.
// Every Law here is proven and none is assumed.

// Under a type parameter, at a value of a function parameter.
law square_nonneg(@Z a)
    proves (a * a >= 0);

law image_square(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) >= @Z(0))
{
    exact square_nonneg(f(x));
}

// The premise of the cited Law is owed at the arguments, here from `h`.
law half(@Z a, @Z b)
    expects (a + a == b)
    proves (b - a == a);

law rewritten_by_half(@Fn<@Z, @Prop> P, @Z x, @Z y)
    expects (h : x + x == y, p : P(x))
    proves (P(y - x))
{
    rewrite half(x, y);
    exact p;
}

law bound_half(@Seq<@Z> s, @N i, @Z y)
    expects (g : i < size(s), h : at(s, i) + at(s, i) == y)
    proves (y - at(s, i) == at(s, i))
{
    let e = half(at(s, i), y);
}

// A concrete Law with a written proof, which cites another one. The proof writes
// the numeral `1` without its domain, as no mathematical Law does, so its claim
// is left to the automation and nothing of the attempt remains.
law next_square_nonneg(@Z a)
    proves ((a + 1) * (a + 1) >= 0)
{
    let p = square_nonneg(a);
    exact square_nonneg(a + 1);
}

law image_next_square(@Type T, @Fn<T, @Z> f, T x)
    proves ((f(x) + @Z(1)) * (f(x) + @Z(1)) >= @Z(0))
{
    exact next_square_nonneg(f(x));
}

// The written proof of the cited Law proves its claim, here at a term that the
// automation does not find, from the premise that it names.
law power_at(@Z n)
    expects (forall (@Z y) { y * y <= y * y * y * y })
    proves ((n * n + n) * (n * n + n) <= (n * n + n) * (n * n + n) * (n * n + n) * (n * n + n))
{
    assume h : forall(@Z y) { y * y <= y * y * y * y };
    exact h(n * n + n);
}

law image_power_at(@Fn<@Z, @Z> f, @Z x)
    expects (all : forall(@Z y) { y * y <= y * y * y * y })
    proves ((f(x) * f(x) + f(x)) * (f(x) * f(x) + f(x)) <=
            (f(x) * f(x) + f(x)) * (f(x) * f(x) + f(x)) * (f(x) * f(x) + f(x)) * (f(x) * f(x) + f(x)))
{
    exact power_at(f(x));
}

// A scalar Law, by one `exact` and by a binding.
law divided(@Z a, @Z b)
    expects (b != @Z(0))
    proves (truncDiv(a, b) * b + truncMod(a, b) == a);

law image_divided(@Type T, @Fn<T, @Z> f, T x, @Z b)
    expects (h : b != @Z(0))
    proves (truncDiv(f(x), b) * b + truncMod(f(x), b) == f(x))
{
    exact divided(f(x), b);
}

law divided_beside(@Z a, @Z b)
    expects (all : forall(@Z y) { y * y >= @Z(0) }, h : b != @Z(0))
    proves (truncDiv(a, b) * b + truncMod(a, b) == a)
{
    exact divided(a, b);
}

law read_divided(@Seq<@Z> s, @N i, @Z b)
    expects (g : i < size(s), h : b != @Z(0))
    proves (truncDiv(at(s, i), b) * b + truncMod(at(s, i), b) == at(s, i))
{
    let e = divided(at(s, i), b);
}

// SCHEMA-037. `/`, `%` and `-` on `@N` are partial in a concrete Law. Under its
// premises they have the values of the total operations.
law quotient_and_rest(@Z a, @Z b)
    expects (b != 0)
    proves ((a / b) * b + a % b == a);

law image_quotient_and_rest(@Fn<@Z, @Z> f, @Z x, @Z b)
    expects (h : b != @Z(0))
    proves (truncDiv(f(x), b) * b + truncMod(f(x), b) == f(x))
{
    let e = quotient_and_rest(f(x), b);
}

law natural_quotient(@N a, @N b)
    expects (0 < b)
    proves ((a / b) * b + a % b == a);

law image_natural_quotient(@Fn<@N, @N> f, @N x, @N b)
    expects (h : @N(0) < b)
    proves (natDiv(f(x), b) * b + natMod(f(x), b) == f(x))
{
    let e = natural_quotient(f(x), b);
}

law difference(@N a, @N b)
    expects (b <= a)
    proves (a - b + b == a);

law size_difference(@Type T, @Seq<T> s, @N n)
    expects (h : n <= size(s))
    proves (natSub(size(s), n) + n == size(s))
{
    exact difference(size(s), n);
}

// SCHEMA-034. A bound that the premises of the concrete Law imply but do not
// state is a premise of the statement read, and the use owes it.
law step_at(@Seq<@Z> s, @N i)
    expects ((i + 1 < size(s)) && (forall (@N j) { j + 1 < size(s) ==> at(s, j) <= at(s, j + 1) }))
    proves (at(s, i) <= at(s, i + 1));

law typed_step_at(@Type T, @Seq<@Z> s, @N i, T x)
    expects (n : i + @N(1) < size(s), c : i < size(s),
             up : forall(@N j) { j < size(s) && j + @N(1) < size(s) ==> at(s, j) <= at(s, j + @N(1)) })
    proves (at(s, i) <= at(s, i + @N(1)))
{
    let e = step_at(s, i);
}

// Under a quantifier and in an arm of a choice the bound is a condition.
law below_next(@Seq<@Z> s)
    proves (forall (@N i) { i + 1 < size(s) ==> (at(s, i) <= at(s, i + 1) || at(s, i + 1) < at(s, i)) });

law image_below_next(@Type T, @Seq<@Z> s, T x)
    proves (forall(@N i) {
        i + @N(1) < size(s) ==> i < size(s) ==> (at(s, i) <= at(s, i + @N(1)) || at(s, i + @N(1)) < at(s, i))
    })
{
    let e = below_next(s);
}

law read_or(@Seq<@Z> s, @N i, @Z d)
    expects (size(s) <= i)
    proves ((i + 1 < size(s) ? at(s, i) : d) == d);

law image_read_or(@Type T, @Seq<@Z> s, @N i, @Z d, T x)
    expects (h : size(s) <= i)
    proves (i + @N(1) < size(s) ==> i < size(s) ==> at(s, i) == d)
{
    let e = read_or(s, i, d);
}

// SCHEMA-035. A truth value asserts itself, a logical expression has the value
// of its decision, and the order puts false before true.
law either(bool a, bool b)
    proves (((a || b) == true) ==> (a || b == true));

law chosen_either(@Type T, @Fn<T, bool> f, T x, T y)
    expects (h : holds(f(x)) || holds(f(y)))
    proves (holds(f(x)) || holds(f(y)))
{
    let e = either(f(x), f(y));
}

law left_below(bool a, bool b)
    proves (a <= (a || b));

law image_left_below(@Type T, @Fn<T, bool> f, T x, bool b)
    expects (h : holds(f(x)))
    proves (holds(f(x)) || holds(b))
{
    let e = left_below(f(x), b);
}

law only_right(bool a, bool b)
    expects (a < b)
    proves (!a && b);

law image_only_right(@Type T, @Fn<T, bool> f, T x, bool b)
    expects (h : !holds(f(x)), k : holds(b))
    proves (!holds(f(x)) && holds(b))
{
    exact only_right(f(x), b);
}

law unset(bool a, bool b)
    expects ((a == false) && (b != false))
    proves (!a && b);

law image_unset(@Type T, @Fn<T, bool> f, T x, bool b)
    expects (h : !holds(f(x)), k : holds(b))
    proves (!holds(f(x)) && holds(b))
{
    exact unset(f(x), b);
}

// Numerals alone, an equality with its type, and a binder that hides another.
law doubled(@Z n)
    proves (2 == 0 ? n == 0 : 2 * n - n == n);

law image_doubled(@Fn<@Z, @Z> f, @Z n)
    proves (@Z(2) * f(n) - f(n) == f(n))
{
    let e = doubled(f(n));
}

law typed_equality(@N n)
    proves (Eq<@N>(n + 0, n));

law image_typed_equality(@Fn<@N, @N> f, @N n)
    proves (f(n) + @N(0) == f(n))
{
    exact typed_equality(f(n));
}

law hidden(@Z x)
    expects (forall (@Z x) { x * x >= 0 })
    proves (x * x >= 0);

law image_hidden(@Fn<@Z, @Z> f, @Z n)
    expects (all : forall(@Z y) { y * y >= @Z(0) })
    proves (f(n) * f(n) >= @Z(0))
{
    let e = hidden(f(n));
}
