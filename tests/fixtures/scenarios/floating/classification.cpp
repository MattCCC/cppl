// SPEC: FLOAT-001, FLOAT-003, STDOBL-043
// FLAGS: -ffp-contract=off
// What a classification of the standard library tells about the value it was
// asked of: a value found finite is finite where it is asked again, and nothing
// is told of a value that was not asked.

#include <cmath>

verified int true_a_finite_value_stays_finite(double x)
    ensures (result == 1)
{
    if (std::isfinite(x)) {
        return std::isfinite(x) ? 1 : 0;
    }
    return 1;
}

verified int true_a_value_that_is_not_finite_stays_so(double x)
    ensures (result == 0)
{
    if (!std::isfinite(x)) {
        return std::isfinite(x) ? 1 : 0;
    }
    return 0;
}

verified int false_a_finite_value_is_never_met(double x)
    ensures (result == 0)
{
    if (std::isfinite(x)) {
        return 1;
    }
    return 0;
}

verified int false_every_value_is_finite(double x)
    ensures (result == 1)
{
    return std::isfinite(x) ? 1 : 0;
}
