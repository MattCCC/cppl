// SCHEMA-060, CXXTYPE-016. Below both sizes the empty sequence has the reads of
// every other one: without equal sizes the sequences may differ.
law false_sizes(@Type T, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
