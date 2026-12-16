// Proves the laws of `relative.hpp` from trusted laws only this unit states.
#include "relative.hpp"

trusted law assumed_seven(unsigned x)
    proves (reading(x) == 7u);

trusted law origin_adds_nothing(unsigned x)
    proves (x + origin() == x);

trusted law three_steps_to_nine(unsigned x)
    expects (x == 3u)
    proves (x + 1u == 9u);

proof reads_seven_as_assumed(unsigned x)
    proves (reads_seven(x))
{
    exact assumed_seven(x);
}

proof steps_to_nine_as_assumed(unsigned x)
    proves (steps_to_nine(x))
{
    assume is_three : x == 3u;
    rewrite origin_adds_nothing(x);
    apply three_steps_to_nine(x);
    exact is_three;
}
