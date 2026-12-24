// SCHEMA-060, CXXTYPE-016. The premise states one read, at `k`, for every `i`.
law false_one_index(@Type T, @Seq<T> s, @Seq<T> t, @N k)
    expects (n : size(s) == size(t), h : forall(@N i){k < size(s) && k < size(t) ==> s[k] == t[k]})
    proves (s == t);
