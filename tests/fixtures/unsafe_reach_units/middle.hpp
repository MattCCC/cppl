#pragma once

// Between the unit that holds the unsafe block and the one that relies on it.
struct Pair {
    unsigned first;
    unsigned second;
};

verified void outer()
    ensures (true);

verified void quiet() noexcept
    ensures (true);

// Leaves the address of what it returns with unsafe code.
verified Pair make()
    ensures (result.first == 1u);

verified Pair plain()
    ensures (result.first == 1u);
