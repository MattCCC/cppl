// SPEC: ARITH-014
// Refused twin of handed_options/steps.cpp: the comment in the argument is
// claimed to stand in the string.
#include "../../handed_options/read_once.hpp"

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
    ensures (result == 14u)
{
    return static_cast<unsigned>(sizeof(SAID(a /* and */ b)));
}

law step_is_given()
    proves (forall (@N k) { k + 1 > k });

int main() {
    return letters() == 4u ? static_cast<int>(next(kBase)) : 0;
}
