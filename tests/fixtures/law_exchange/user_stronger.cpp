// The law of `steps.hpp` without its premise, which is false: a law of the same
// name says nothing about what it states.
inline pure unsigned scaled_square(unsigned k, unsigned m) {
    return k * m * m;
}

law constant_from_steps(unsigned k, unsigned n)
    proves (scaled_square(k, n) == scaled_square(k, 0u));
