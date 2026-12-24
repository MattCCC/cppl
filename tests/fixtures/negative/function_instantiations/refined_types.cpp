// What an explicit instantiation declares may be written with a refinement, by
// its name, an alias or as its base type, and the body it instantiates owes the
// refinement all the same. Every one here leaves it unmet, or a contract that
// supposes more of a refined parameter than its predicate says.
type Small = unsigned where (self <= 100u);
using Alias = Small;

template <class T>
verified Small narrowed(T x)
{
    return x;
}

template Small narrowed(unsigned);
template Alias narrowed<unsigned char>(unsigned char);
template unsigned narrowed<unsigned short>(unsigned short);

template <int N>
verified unsigned scaled(Small x)
    ensures (result <= 100u)
{
    return x * 2u;
}

template unsigned scaled<1>(Small);

int main() {
    return 0;
}
