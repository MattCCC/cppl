// SCHEMA-097. A false claim over a type parameter beside the quantified fact:
// `f(x) < k + 1` does not give `f(x) < k`.
law false_any(@Type T, @Fn<T, @Prop> P, @Fn<T, @N> f, T x, @N k)
    expects (a : forall(T y){f(y) < k ==> P(y)}, b : f(x) < k + @N(1))
    proves (f(x) < k);
