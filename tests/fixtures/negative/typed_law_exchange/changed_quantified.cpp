// SCHEMA-100. A Law that is proven through its concrete form here. It states the
// order of provider.cpp the other way round.
law scaled_by_each(@Z a, @Z b, @Z c)
    expects (a <= b && @Z(0) <= c)
    proves (forall(@N k) { b * toInt(k) * c <= a * toInt(k) * c });
