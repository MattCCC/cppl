// SCHEMA-100. An interface has no room for the evidence of the first Law of
// this file, however few it records. The other is recorded.
law bits_of_words(unsigned a, unsigned b)
    proves (((a & b) == ~0u) == (a == ~0u ? b == ~0u : false) && ((a | b) == 0u) == (a == 0u ? b == 0u : false));

law small_words(unsigned a, unsigned b)
    expects (a <= b && b <= 1000u)
    proves (a + b <= 2000u);
