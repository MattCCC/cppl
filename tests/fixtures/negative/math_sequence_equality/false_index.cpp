// SCHEMA-060, CXXTYPE-016. One index with equal reads is not every index.
law false_index(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : exists(@N i){i < size(s) && i < size(t) && s[i] == t[i]})
    proves (s == t);
