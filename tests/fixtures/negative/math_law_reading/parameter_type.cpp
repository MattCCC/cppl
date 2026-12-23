// SCHEMA-008. The proof names a mathematical Law, and no mathematical Law is
// stated over a C++ type.
law same(@Type T, T a)
    proves (a == a);

law parameter_type(unsigned x)
    proves (x == x)
{
    let e = same(@Z, @Z(x));
    refl;
}
