// SCHEMA-029. Equal reads are no equal indices.
law false_indices(@Type T, @Prop P, @Seq<T> s, @N i, @N j)
    expects (u : i < size(s), v : j < size(s), p : P, d : P ==> at(s, i, u) == at(s, j, v))
    proves (i == j);
