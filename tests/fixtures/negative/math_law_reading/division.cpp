// SCHEMA-008, SCHEMA-037. The proof names a mathematical Law, so the statement
// is that of one, where division is a total operation with a name of its own.
law halves(@Z a)
    proves (truncDiv(a, @Z(2)) * @Z(2) + truncMod(a, @Z(2)) == a);

law division(@Z x)
    proves (x / @Z(2) * @Z(2) + truncMod(x, @Z(2)) == x)
{
    exact halves(x);
}
