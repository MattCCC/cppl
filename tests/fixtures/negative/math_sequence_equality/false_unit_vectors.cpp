// SPEC: SCHEMA-060. Two length-one vectors can have different elements.
law false_unit_vectors(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t)
    expects (a : n == @N(1))
    proves (heq(s, t));
