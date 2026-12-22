// Names reserved to the implementation by what they are, not by linkage or
// namespace: a function at global namespace scope whose name the C standard
// library declares, here with C++ linkage, whatever its signature
// ([extern.names]), and a function whose name C++ reserves ([lex.name]).
// Neither is covered, nor is a call of either; a function of the same name in
// a namespace of the program's is, and so is its caller (SPEC.md MEM-052,
// MEM-058).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

int abs(int v)
{
    return v;
}

unsigned calls_abs(unsigned a)
{
    int r = abs(1);
    return a;
}

int __twice(int v)
{
    return v;
}

namespace own {
int abs(int v)
{
    return v;
}
} // namespace own

unsigned stays(unsigned a)
{
    int r = own::abs(1);
    return a;
}
