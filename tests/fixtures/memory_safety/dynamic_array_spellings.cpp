// A `new` of an array type spelled with no `[` the lowering reads, through a
// template specialization or a builtin type transformation, is refused by name
// for what it is. A compile lowers the preprocessed unit, so an array type, a
// bound and a scalar type a macro writes are covered (SPEC.md MEM-064).
#include <type_traits>

#define FOUR unsigned[4]
#define ARRAY(n) unsigned[n]
#define COUNT 3
#define SCALAR unsigned

verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

void library_alias()
{
    unsigned* p = new std::remove_reference_t<unsigned (&)[5]>();
    delete[] p;
}

void transformed()
{
    unsigned* p = new __remove_reference_t(unsigned (&)[3]);
    delete[] p;
}

void macro_bare()
{
    unsigned* p = new FOUR;
    delete[] p;
}

void macro_function()
{
    unsigned* p = new ARRAY(2);
    delete[] p;
}

unsigned macro_bound()
{
    unsigned* p = new unsigned[COUNT]{};
    unsigned v = p[1];
    delete[] p;
    return v;
}

unsigned macro_scalar(unsigned x)
{
    unsigned* p = new SCALAR(x);
    unsigned v = *p;
    delete p;
    return v;
}
