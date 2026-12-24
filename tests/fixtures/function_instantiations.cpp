// SPEC: TEMPLATE-001, STDMODEL-020
// An explicit instantiation has the body it instantiates verified, whether it
// states the template arguments or leaves them to be deduced from the type it
// declares, and whether it names the template plainly, in parentheses, by a
// qualified name, among overloads or as a member. No function here is called by
// a verified one. negative/function_instantiations/ instantiates contracts that
// are false.

template <class T>
verified T same(T x)
    ensures (result == x)
{
    return x;
}

template long same(long);
template unsigned same<>(unsigned);
template int same<int>(int);
template short(same)(short);
template char(same<char>)(char);
template unsigned short ::same<unsigned short>(unsigned short);

// Two templates of one name: the declared type chooses, also where the template
// arguments are stated.
template <class T>
verified T larger(T x, T y)
    ensures (result >= x && result >= y)
{
    return x > y ? x : y;
}

template <class T>
verified T larger(T x, T y, T z)
    ensures (result >= x && result >= y && result >= z)
{
    if (x > y) {
        return x > z ? x : z;
    }
    return y > z ? y : z;
}

template int larger<int>(int, int);
template int larger<int>(int, int, int);
template unsigned larger(unsigned, unsigned);
template unsigned larger(unsigned, unsigned, unsigned);

// A value as an argument, whose brackets hold an expression.
template <int N>
verified bool within(int x)
    ensures (result == (x < N))
{
    return x < N;
}

template bool within<(2 + 3)>(int);
template bool within<sizeof(int) * 2>(int);

namespace numbers {
struct Pair {
    unsigned first;
    unsigned second;
};

template <class T>
verified unsigned first_of(T pair)
    ensures (result == pair.first)
{
    return pair.first;
}

template <class T>
verified T next(T x)
    ensures (result == x + 1u)
{
    return x + 1u;
}
} // namespace numbers

// `Pair` after the qualified name is looked up in `numbers`, as C++ does it.
template unsigned numbers::first_of(Pair);
template unsigned numbers::next<unsigned>(unsigned);
template unsigned long(::numbers::next<unsigned long>)(unsigned long);
template unsigned long long numbers::next(unsigned long long);

// A member, whose name needs no access in an explicit instantiation.
class Kept {
    template <class T>
    verified T held(T x)
        ensures (result == x)
    {
        return x;
    }
};

template int Kept::held<int>(int);
template unsigned Kept::held(unsigned);

template <int N> struct Counted {
    template <class T>
    verified bool reached(T x)
        ensures (result == (x == N))
    {
        return x == N;
    }
};

template bool Counted<(2 + 1)>::reached<int>(int);
template bool Counted<4>::reached(int);

int main() {
    const bool kept = same(3L) == 3L && same<short>(4) == 4 && larger(1, 2) == 2 && larger(1u, 3u, 2u) == 3u;
    const bool counted = within<5>(4) && !within<8>(8) && numbers::first_of(numbers::Pair{6u, 7u}) == 6u;
    return kept && counted && numbers::next(1ul) == 2ul ? 0 : 1;
}
