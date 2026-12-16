// Refused twin of fixtures/memory_safety/covered_value.cpp
// (tests/negative/refused_twins.sh): the same program, except that the value
// returned is claimed to be another.
verified unsigned covered_value(unsigned x)
    ensures (result == x + 1u)
{
    return x;
}
