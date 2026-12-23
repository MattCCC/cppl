// SCHEMA-008, SCHEMA-027. The proof names a mathematical Law, so the statement
// is that of one, where a numeral is written with its domain.
law same(@Type T, T a)
    proves (a == a);

law bare_numeral(@Z x)
    proves (x + 0 == x)
{
    let e = same(@Z, x);
}
