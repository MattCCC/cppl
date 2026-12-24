// SCHEMA-060, CXXTYPE-016. The reads are equal below `k` alone.
law false_condition(@Type T, @Seq<T> s, @Seq<T> t, @N k)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) && i < k ==> s[i] == t[i]})
    proves (s == t);
