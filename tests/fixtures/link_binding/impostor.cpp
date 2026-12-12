// Ordinary C++ defining the functions `bounded.cpp` proves, under the same
// native symbols, with nothing proven of them: an object a link could be
// given in place of the one the records are bound to, or beside it.
unsigned bounded_add(unsigned x, unsigned y) {
    return x * y + 250u;
}

unsigned halve(unsigned x) {
    return x + 1u;
}
