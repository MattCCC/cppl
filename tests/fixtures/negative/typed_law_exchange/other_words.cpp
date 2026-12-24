// SCHEMA-100. A false Law under the name of the one of wide_provider.cpp that
// the interface of that unit has no room for.
law bits_of_words(unsigned a, unsigned b)
    proves (((a | b) == ~0u) == (a == ~0u ? b == ~0u : false));
