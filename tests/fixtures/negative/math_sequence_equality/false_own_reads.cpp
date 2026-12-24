// SCHEMA-060, CXXTYPE-016. The premise states the reads of `s` equal to themselves.
law false_own_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == s[i]})
    proves (s == t);
