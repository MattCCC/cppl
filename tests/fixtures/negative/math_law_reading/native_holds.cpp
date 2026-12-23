// SCHEMA-008. The statement calls a C++ function that has the name of an
// operation of mathematical Laws, so it is not read as one of those.
law same(@Type T, T a)
    proves (a == a);

pure bool holds(bool value) {
    return !value;
}

law native_holds(bool b)
    proves (holds(b) == holds(b))
{
    let e = same(bool, b);
    refl;
}
