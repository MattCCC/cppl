// SPEC: REFINEOBL-001, MODULE-001
// `Raw` is a plain alias of a header this unit imports as a module, beside a
// refinement of this unit's own. A parameter of the alias carries no
// predicate, so `f` states what it needs of `x`, and one of the refinement
// carries its own, so `g` states nothing. `negative/imported_offsets` is the
// unit in which the alias was read as the refinement, and
// `e2e/imported_offsets.sh` runs this one.

#include "raw.h"

type Positive = int where (self > 0);

verified int f(Raw x)
    expects (x > 0)
    ensures (result > 0)
{
    return x;
}

verified int g(Positive x)
    ensures (result > 0)
{
    return x;
}

int main() {
    return f(1) - 1;
}
