// SPEC: STDMODEL-003, ARITH-011
// A pure function is a total definition its callers unfold with nothing owed,
// and C++ defines a payload read only in the state that holds it: a pure body
// reading one is no definition, and as a verified body its read owes the state,
// which nothing here establishes. A specification reads payloads; a
// definition does not.
#include <optional>

verified pure int payload(std::optional<int> o)
    ensures (o.has_value() ==> result == *o)
{
    return *o;
}
