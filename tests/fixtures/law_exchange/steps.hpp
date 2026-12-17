// A law two units state and one proves (SPEC.md TU-004, LAW-007). `prover.cpp`
// holds its proof, using induction at two arguments. `user.cpp` states it and
// takes the proof from the verification interface of `prover.cpp`, for its own
// kernel to check. `tests/e2e/law_exchange.sh` compiles both, and the units
// beside them that must not be given the proof.
#pragma once

inline pure unsigned scaled_oblong(unsigned k, unsigned m) {
    return k * m * (m + 1u);
}

law constant_from_steps(unsigned k, unsigned n, unsigned other)
    expects (forall (unsigned m) { scaled_oblong(k, m + 1u) == scaled_oblong(k, m) })
    proves (scaled_oblong(k, n) == scaled_oblong(k, other * other));
