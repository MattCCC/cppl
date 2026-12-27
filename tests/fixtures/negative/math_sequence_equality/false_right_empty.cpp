// SPEC: SCHEMA-060. The first length has no path to zero.
law false_right_empty(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : @N(0) == size(t))
    proves (s == t);
