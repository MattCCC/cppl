// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-027
// Specializations libclang reports with one list of template arguments: of one
// value at two types, and of two local classes of one name in two functions.
// Each is checked against the contract instantiated for it, and the program
// checks every contract where it runs. An explicit specialization that is not
// `verified` is an ordinary function: it states no contract, owes the
// template's nothing and is not counted as proven, whether an expression of
// the program names it or only the body of an instantiation does.
// `negative/specialization_arguments_claims.cpp` and
// `negative/specialization_arguments_instantiated.cpp` call such a
// specialization from verified code,
// `negative/specialization_arguments_types.cpp` states contracts true of one
// specialization and false of the other, and
// `negative/specialization_arguments.sh` refuses each.

#include <cstdio>

template <auto V>
verified unsigned long size()
    ensures (result == sizeof(V))
{
    return sizeof(V);
}

verified unsigned long sizes()
    ensures (result == 5ul)
{
    unsigned long wide = size<1>();
    return wide + size<static_cast<char>(1)>();
}

template <auto V>
verified unsigned long width()
    ensures (result == sizeof(V))
{
    return sizeof(V);
}

template <> unsigned long width<'\2'>() {
    return 7ul;
}

verified unsigned long widths()
    ensures (result == 4ul)
{
    return width<2>();
}

template <class T> unsigned long plain() {
    return width<static_cast<T>(2)>();
}

template <class T>
verified int value(T)
    ensures (result == T::k)
{
    return T::k;
}

int first() {
    struct S {
        enum { k = 1 };
    };
    return value(S{});
}

int second() {
    struct S {
        enum { k = 2 };
    };
    return value(S{});
}

int main() {
    std::printf("%lu %lu %lu %lu %d %d\n", sizes(), widths(), width<'\2'>(), plain<char>(), first(), second());
}
