// SCHEMA-060, CXXTYPE-016. The longer sequence may have further elements.
law false_ordered_sizes(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) <= size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
