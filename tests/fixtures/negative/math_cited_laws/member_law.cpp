// SCHEMA-098. A Law that a class states about its values is none about
// mathematical domains.
struct Counter {
    unsigned count;
    law count_same()
        proves (count == count);
};

law member_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) == f(x))
{
    exact count_same();
}
