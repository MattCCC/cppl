// SPEC: CLASS-010, UNSAFE-005, LOOP-005, REFINE-061
// `Gauge::settle` of fixtures/cross_feature/effects_client.cpp with an unsafe
// write before its loop. The value at the head is the one every iteration
// leaves or the one the loop was entered with, and the head is not charged
// again where the function returns: entering the loop is charged `Small` for
// `level` and cannot show it, since the block left 50 there, which is what a
// loop that runs no iteration returns with (TRUST.md TCB-OBJ-009).
type Small = unsigned where (self < 10u);

struct Gauge {
    Small level;

    verified void settle(unsigned n)
        expects (level < 10u)
    {
        unsafe {
            level = 50u;
        }
        unsigned i = 0u;
        while (i < n)
            invariant (i <= n)
        {
            level = 5u;
            i = i + 1u;
        }
    }
};
