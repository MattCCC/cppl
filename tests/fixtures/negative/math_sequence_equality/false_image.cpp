// SCHEMA-060, CXXTYPE-016. Equal images of the reads are not equal reads.
law false_image(@Type T, @Type U, @Fn<T, U> f, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> f(s[i]) == f(t[i])})
    proves (s == t);
