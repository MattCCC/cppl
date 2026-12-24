// The law of `steps.hpp` without its premise, which is false: a law of the same
// name says nothing about what it states.
inline pure unsigned scaled_oblong(unsigned k, unsigned m) {
    return k * m * (m + 1u);
}

law constant_from_steps(unsigned k, unsigned n, unsigned other)
    proves (scaled_oblong(k, n) == scaled_oblong(k, other * other));
