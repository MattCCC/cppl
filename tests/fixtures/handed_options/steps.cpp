// SPEC: ARITH-014
// A program whose exit status says which macros and headers it was read with.
// tests/integration/handed_options.sh gives it those with the options that
// `-Wp,` and `-Xpreprocessor` hand on.
#include "read_once.hpp"

#ifndef STEP
#define STEP 1u
#endif

#define SAID(text) #text

verified unsigned next(unsigned value)
    expects (value < 100u)
    ensures (result == value + STEP)
{
    return value + STEP;
}

// A comment in an argument is one space of the string (C++ [lex.phases]).
verified unsigned letters()
    ensures (result == 4u)
{
    return static_cast<unsigned>(sizeof(SAID(a /* and */ b)));
}

law step_is_given()
    proves (forall (@N k) { k + 1 > k });

int main() {
    return letters() == 4u ? static_cast<int>(next(kBase)) : 0;
}
