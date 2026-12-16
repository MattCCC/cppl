// The law of `steps.hpp` word for word, over a function of the same name that
// is defined otherwise: the proof was written for another definition.
inline pure unsigned scaled_square(unsigned k, unsigned m) {
    return k * m * m + 1u;
}

law constant_from_steps(unsigned k, unsigned n)
    expects (forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) })
    proves (scaled_square(k, n) == scaled_square(k, 0u));
