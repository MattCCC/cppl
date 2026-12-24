// SCHEMA-100. The unit that proves the Laws. The automation proves none of the
// Laws with a body without it.
law only_here(@Type T, @Fn<T, @Prop> p, T a)
    expects (h : p(a))
    proves (p(a));

law image_exists(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)})
{
    decompose h {
        components(x, px) => {
            let qx : q(f(x)) = k(x);
        }
    }
}

// Its claims name a claim of the Law before.
law image_of_image(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> p(f(x))}, l : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)})
{
    let once : exists(T y){p(y)} = image_exists(T, f, p, p);
    exact image_exists(T, f, p, q);
}

// The certificate of a claim does not say whose it is. The claim of this Law is
// the first step of the proof before, and the two Laws after it have one.
law image_once(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> p(f(x))}, l : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){p(y)})
{
    exact image_exists(T, f, p, p);
}

law image_there(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)})
{
    exact image_exists(T, f, p, q);
}

law image_there_too(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (exists(T y){q(y)})
{
    exact image_exists(T, f, p, q);
}

// Strong induction, stated with a definition.
@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i < m ==> P(i) };

law strong(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n))
{
    let all : below(P, n) = {
        induction n {
            zero => {
            }

            successor(k) => {
                assume ih : below(P, k);
                let pk : P(k) = step(k);
                let next : forall(@N i){i < k + @N(1) ==> P(i)} = {
                    assume b : i < k + @N(1);
                    let c : i < k || i == k = {
                    }
                    cases c {
                        alternative<0> => {
                            assume lt : i < k;
                            exact ih(i);
                        }

                        alternative<1> => {
                            assume e : i == k;
                            rewrite e;
                            exact pk;
                        }
                    }
                }
                exact next;
            }
        }
    }
    exact step(n);
}

@inductive Light {
    Stop;
    Go;
}

law every_light(@Fn<Light, @Prop> p, Light l)
    expects (s : p(Stop), g : p(Go))
    proves (p(l));

// A Law that is read as C++. The body that cites it makes a claim of it.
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

// A Law with a scalar certificate. Its citation makes a claim of it as well.
law doubled(@N n)
    proves (toInt(n) + toInt(n) == @Z(2) * toInt(n));

law image_doubled(@Fn<@Z, @N> f, @Z x)
    proves (toInt(f(x)) + toInt(f(x)) == @Z(2) * toInt(f(x)))
{
    let twice = doubled(f(x));
    exact twice;
}

// The integers do not have this Law.
law widened(@N a, @N b, @N c)
    expects (h : a <= b)
    proves (a * c <= b * c);

law wider(@Z a, @Z b, @Z c)
    expects (h : a <= b, p : @Z(0) <= c)
    proves (a * c <= b * c);

// The proof makes this Law a mathematical one (SCHEMA-008).
law twice_wider(@Z a, @Z b, @Z c)
    expects (a <= b && @Z(0) <= c)
    proves (a * c * c <= b * c * c)
{
    let once = wider(a, b, c);
    let twice = wider(a * c, b * c, c);
}

// Without their proofs a scalar certificate states the first of these Laws, and
// the second is proven through its concrete form (SCHEMA-034).
law scaled(@N n, @Z b, @Z c)
    expects (h : toInt(n) <= b, p : @Z(0) <= c)
    proves (toInt(n) * c * c <= b * c * c)
{
    let once = wider(toInt(n), b, c);
    let twice = wider(toInt(n) * c, b * c, c);
}

law scaled_by_each(@Z a, @Z b, @Z c)
    expects (a <= b && @Z(0) <= c)
    proves (forall(@N k) { a * toInt(k) * c <= b * toInt(k) * c })
{
    let once = wider(a, b, toInt(k));
    let twice = wider(a * toInt(k), b * toInt(k), c);
}
