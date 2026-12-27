// SPEC: SCHEMA-060. Equal positive lengths still require equal reads.
law false_singletons(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == @N(1), b : size(s) == size(t))
    proves (s == t);
