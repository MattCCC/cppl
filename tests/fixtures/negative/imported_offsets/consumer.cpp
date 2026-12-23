// SPEC: REFINEOBL-001, MODULE-001
// `Raw` is a plain alias of a header this unit imports as a module, so its
// declaration stands in another file, at the offset the refinement `Positive`
// has in this unit's text. It was read as that refinement: `x` was taken to be
// positive and the contract proven, while `main` passes -1 and the program
// returns it. `negative/imported_offsets.sh` refuses the unit.
// The two offsets meet where the unit is compiled from its own directory under
// its own name, as the test compiles it; `unit_imported_offsets_test` states
// the collision for every compilation.

#include "raw.h"

type Positive = int where (self > 0);

verified int f(Raw x)
    ensures (result > 0)
{
    return x;
}

int main() {
    return f(-1);
}
