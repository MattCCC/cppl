// SCHEMA-008. The proof names a mathematical Law, and a member of a class is
// stated of an object of that class.
law same(@Type T, T a)
    proves (a == a);

struct Counter {
    unsigned count;

    law member_proof(@Z x)
        proves (x == x)
    {
        let e = same(@Z, x);
        refl;
    }
};
