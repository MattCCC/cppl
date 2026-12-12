// RFC 0032: CLI-020
// The twin of objective_cpp/interfaces/client.cpp: `quadruple` claims one more
// than four times its argument, which twice.h's contract, imported from the
// interface of twice.cpp, rules out.

#include "twice.h"

verified int quadruple(int value)
    expects (value >= 0 && value <= 500)
    ensures (result == value * 4 + 1)
{
    return twice(twice(value));
}
