// SCHEMA-060, CXXTYPE-016. One of the two sequences has no element, the other may.
law false_empty(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == @N(0))
    proves (s == t)
{
    let h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]} = {
    }
}
