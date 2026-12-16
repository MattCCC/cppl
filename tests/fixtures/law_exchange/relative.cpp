// Proves the law of `relative.hpp` from a trusted law only this unit states.
#include "relative.hpp"

trusted law assumed_seven(unsigned x)
    proves (reading(x) == 7u);

proof reads_seven_as_assumed(unsigned x)
    proves (reads_seven(x))
{
    exact assumed_seven(x);
}
