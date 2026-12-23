// SCHEMA-008, SCHEMA-037. The proof names a mathematical Law, so the statement
// is that of one, where a remainder is a total operation with a name of its own.
law halves(@Z a)
    proves (truncDiv(a, @Z(2)) * @Z(2) + truncMod(a, @Z(2)) == a);

law remainder(@Z x)
    proves (truncDiv(x, @Z(2)) * @Z(2) + x % @Z(2) == x)
{
    let e = halves(x);
    exact e;
}
