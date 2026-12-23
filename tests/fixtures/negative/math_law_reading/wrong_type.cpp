// SCHEMA-008, SCHEMA-067. The type that the proof passes is the type of the
// value beside it.
law same(@Type T, T a)
    proves (a == a);

law wrong_type(@Z x)
    proves (x == x)
{
    let e = same(@Seq<@Z>, x);
}
