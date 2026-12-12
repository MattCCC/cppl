// Refused twin of fixtures/shared_headers/consumer.cpp (tests/negative/refused_twins.sh):
// the same program, except that halved claims a result of at least 1, which
// half's contract does not give for an argument below 2.
#include "half.h"

verified int halved(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result >= 1 && result <= value)
{
    return half(value);
}

int main() {
    return halved(8) == 4 ? 0 : 1;
}
