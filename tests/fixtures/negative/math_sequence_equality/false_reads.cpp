// SCHEMA-060, CXXTYPE-016. Equal sizes alone say nothing about the elements.
law false_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t))
    proves (s == t);
