// SCHEMA-029, CXXTYPE-016. Equal sizes are no equal sequences.
law false_sequences(@Type T, @Prop P, @Seq<T> s, @Seq<T> t)
    expects (p : P, d : P ==> size(s) == size(t))
    proves (s == t);
