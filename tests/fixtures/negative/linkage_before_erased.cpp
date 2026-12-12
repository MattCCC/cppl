// A linkage specification, or a GNU attribute, before a C++L declaration that
// is erased from the program: a law, a proof, a refinement type, a trusted law
// and a ghost. None has a linkage, a symbol or attributes, and erasing it
// would leave the specification to the function declared after it, so each is
// refused by name (RFC 0032 CLI-029).

extern "C" law linked_law(unsigned x)
    proves (x == x);

extern "C++" proof linked_proof(unsigned x)
    proves (x == x)
{
    refl;
}

extern "C" type Linked = unsigned where (self < 10u);

__attribute__((unused)) trusted law attributed_law(unsigned x)
    proves (x + 0u == x);

extern "C" ghost unsigned linked_ghost = 0u;

int declared_after(int value) {
    return value;
}
