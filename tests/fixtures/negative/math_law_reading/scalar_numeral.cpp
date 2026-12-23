// SCHEMA-027. A numeral of a Law with a scalar certificate is written with its
// domain as well.
law scalar_numeral(@Z x)
    proves (truncDiv(x, @Z(1)) == x + 0);
