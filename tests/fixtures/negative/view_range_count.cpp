// SPEC: VERIFIED-049, STDMODEL-029
#include <span>

verified void counted(std::span<const unsigned> v)
    expects (valid_range(v, 1u))
    ensures (true)
{}
