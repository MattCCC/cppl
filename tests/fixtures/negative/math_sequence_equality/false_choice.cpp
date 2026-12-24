// SCHEMA-060, CXXTYPE-016. Each index has equal reads or satisfies `p`.
law false_choice(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@N, @Prop> p)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i] || p(i)})
    proves (s == t);
