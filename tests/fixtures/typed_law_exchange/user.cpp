// SCHEMA-100. A unit that states Laws of provider.cpp without their proofs. It
// states them in another order, after a Law of its own, and not the Law that a
// proof of the provider cites. The names of the parameters and of the premises
// are its own.
law own(@Type T, @Fn<T, T> f, T a)
    expects (h : f(a) == a)
    proves (f(f(a)) == a);

@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i < m ==> P(i) };

law strong(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n));

law image_of_image(@Type A, @Fn<A, A> g, @Fn<A, @Prop> r, @Fn<A, @Prop> s)
    expects (some : exists(A x){r(x)}, keeps : forall(A x){r(x) ==> r(g(x))}, moves : forall(A x){r(x) ==> s(g(x))})
    proves (exists(A y){s(y)});

// Each of these Laws has its claim in common with another one of provider.cpp.
law image_there_too(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)});

law image_there(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)});

law image_once(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> p(f(x))}, l : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){p(y)});

@inductive Light {
    Stop;
    Go;
}

law every_light(@Fn<Light, @Prop> p, Light l)
    expects (s : p(Stop), g : p(Go))
    proves (p(l));

// The premise has a name here, so that this Law is a mathematical one without
// its proof. What it states is the same.
law twice_wider(@Z a, @Z b, @Z c)
    expects (both : a <= b && @Z(0) <= c)
    proves (a * c * c <= b * c * c);

law scaled(@N m, @Z u, @Z v)
    expects (toInt(m) <= u, positive : @Z(0) <= v)
    proves (toInt(m) * v * v <= u * v * v);

law scaled_by_each(@Z a, @Z b, @Z c)
    expects (a <= b && @Z(0) <= c)
    proves (forall(@N k) { a * toInt(k) * c <= b * toInt(k) * c });

// A scalar certificate states this Law in both units. The interface holds a
// claim of it too, which provider.cpp has because a body cites the Law there.
law doubled(@N n)
    proves (toInt(n) + toInt(n) == @Z(2) * toInt(n));

// This Law is read as C++ in both units. The claim of it that the next body
// cites (SCHEMA-098) is that of the interface.
law power_at(@Z n)
    expects (forall (@Z y) { y * y <= y * y * y * y })
    proves ((n * n + n) * (n * n + n) <= (n * n + n) * (n * n + n) * (n * n + n) * (n * n + n));

law power_again(@Z n)
    expects (all : forall(@Z y) { y * y <= y * y * y * y })
    proves ((n * n + n) * (n * n + n) <= (n * n + n) * (n * n + n) * (n * n + n) * (n * n + n))
{
    exact power_at(n);
}

// The interface states something else under these names, and this unit proves
// its own Laws.
law only_here(@Type T, @Fn<T, @Prop> p, T a, T b)
    expects (h : p(a), e : a == b)
    proves (p(b));

law image_doubled(@Z x)
    proves (x + x == @Z(2) * x);

// A body cites a Law that is taken as any other earlier Law.
law strong_at_two(@Fn<@N, @Prop> P)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(@N(2)))
{
    exact strong(P, @N(2));
}

law scaled_by_size(@Type T, @Seq<T> q, @Z b, @Z c)
    expects (h : toInt(size(q)) <= b, positive : @Z(0) <= c)
    proves (toInt(size(q)) * c * c <= b * c * c)
{
    exact scaled(size(q), b, c);
}

law again(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> p(f(x))}, l : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)})
{
    exact image_of_image(T, f, p, q);
}
