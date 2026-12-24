// The law of `steps.hpp` word for word, over a function of the same name that
// is defined otherwise: the proof was written for another definition.
inline pure unsigned scaled_oblong(unsigned k, unsigned m) {
    return k * m * (m + 1u) + 1u;
}

law constant_from_steps(unsigned k, unsigned n, unsigned other)
    expects (forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) })
    proves (scaled_oblong(k, n) == scaled_oblong(k, other * other));
