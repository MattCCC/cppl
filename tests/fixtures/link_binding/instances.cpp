// Instances of a verified template (SPEC.md BIND-001). An instantiation,
// implicit or explicit, is emitted by every unit that uses it and a link keeps
// any one copy, as for an inline function, so no record of it is written: an
// ELF object defines it weakly, and a COFF object in a COMDAT section that
// llvm-nm writes as code. An explicit specialization is an ordinary definition
// of its own, bound to its symbol like any other function.
// `tests/negative/link_binding_formats.sh` compiles it for each object format.

template <unsigned N>
verified unsigned clamp_to(unsigned x)
    expects (x < N)
    ensures (result < N)
{
    return x;
}

template <>
verified unsigned clamp_to<4u>(unsigned x)
    expects (x < 4u)
    ensures (result < 4u)
{
    return x;
}

template unsigned clamp_to<8u>(unsigned x);

verified unsigned within_two(unsigned x)
    expects (x < 2u)
    ensures (result < 2u)
{
    return clamp_to<2u>(x);
}
