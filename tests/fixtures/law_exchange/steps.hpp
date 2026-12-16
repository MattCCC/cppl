// A law two units state and one proves (SPEC.md TU-004, LAW-007). `prover.cpp`
// holds its proof, an induction no strategy finds; `user.cpp` states it and
// takes the proof from the verification interface of `prover.cpp`, for its own
// kernel to check. `tests/e2e/law_exchange.sh` compiles both, and the units
// beside them that must not be given the proof.
#pragma once

inline pure unsigned scaled_square(unsigned k, unsigned m) {
    return k * m * m;
}

law constant_from_steps(unsigned k, unsigned n)
    expects (forall (unsigned m) { scaled_square(k, m + 1u) == scaled_square(k, m) })
    proves (scaled_square(k, n) == scaled_square(k, 0u));
