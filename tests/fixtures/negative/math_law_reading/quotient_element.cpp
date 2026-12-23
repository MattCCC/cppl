// SCHEMA-008, SCHEMA-012. The name inside the type is that of a quotient, not
// one of C++, so the Law is mathematical, and no sequence holds its values.
@quotient Residue(@Z x, @Z y) = truncMod(x - y, @Z(2)) == @Z(0);

law quotient_element(@Seq<Residue> s)
    proves (size(s) == size(s));
