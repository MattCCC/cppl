// SCHEMA-008. A Law that is mathematical because of its proof is proven as any
// other: this one is false at every integer.
law same(@Type T, T a)
    proves (a == a);

law false_conclusion(@Z x)
    proves (x + @Z(1) == x)
{
    let e = same(@Z, x);
}
