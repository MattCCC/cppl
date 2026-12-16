// States the laws of `relative.hpp` and, as trusted laws of its own, everything
// their proofs suppose: in another order than `relative.cpp` and one of them
// under another name. It takes the proofs, and rests on its own trusted laws.
#include "relative.hpp"

trusted law three_steps_to_nine(unsigned y)
    expects (y == 3u)
    proves (y + 1u == 9u);

trusted law nothing_is_added(unsigned x)
    proves (x + origin() == x);

trusted law assumed_seven(unsigned x)
    proves (reading(x) == 7u);

// Rests on what the law it names rests on, across the unit that proved it.
proof seven_again(unsigned y)
    proves (reading(y) == 7u)
{
    exact reads_seven(y);
}
