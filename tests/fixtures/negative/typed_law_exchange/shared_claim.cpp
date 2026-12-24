// SCHEMA-100. The interface holds one claim for two Laws of provider.cpp. Under
// the name of the second it proves what it states and not this conclusion.
law image_there_too(@Type T, @Fn<T, T> f, @Fn<T, @Prop> p, @Fn<T, @Prop> q)
    expects (h : exists(T x){p(x)}, k : forall(T x){p(x) ==> q(f(x))})
    proves (forall(T y){q(y)});
