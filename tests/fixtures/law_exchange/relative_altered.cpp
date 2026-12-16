// States trusted laws of the names `relative.cpp` gives its own, the first of
// them assuming less than its proof supposes. A name is no assumption: the law
// resting on it is not proven here, and no report may say that it is.
#include "relative.hpp"

trusted law assumed_seven(unsigned x)
    expects (x == 7u)
    proves (reading(x) == 7u);

trusted law origin_adds_nothing(unsigned x)
    proves (x + origin() == x);

trusted law three_steps_to_nine(unsigned x)
    expects (x == 3u)
    proves (x + 1u == 9u);
