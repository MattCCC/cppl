// SPEC: SCHEMA-060. The second length has no path to zero.
law false_left_empty(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> r)
    expects (a : size(s) == @N(0), b : size(r) == size(s))
    proves (s == t);
