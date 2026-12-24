// SCHEMA-029. Another field of the same dictionary.
@structure Paired(@Type T) { @Fn<T, T> step; @Fn<T, T> back; };
law false_field(@Type T, @Instance<Paired<T>> s, @Prop P, T a, T b)
    expects (p : P, d : P ==> s.step(a) == s.step(b))
    proves (s.back(a) == s.back(b));
