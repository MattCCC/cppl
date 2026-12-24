// Each template is instantiated once, by an explicit instantiation of another
// form, and its contract is false at the argument that is stated or deduced
// there: a body that only such an instantiation instantiates is checked too.

// `x + 1` is 256 at 255, and the result is 0.
template <class T>
verified T deduced(T x)
    ensures (result == x + 1)
{
    return static_cast<T>(x + 1);
}

template unsigned char deduced(unsigned char);

template <class T>
verified T empty_list(T x)
    ensures (result == x + 1)
{
    return static_cast<T>(x + 1);
}

template unsigned char empty_list<>(unsigned char);

template <class T>
verified T parenthesized(T x)
    ensures (result == x + 1)
{
    return static_cast<T>(x + 1);
}

template unsigned char(parenthesized<unsigned char>)(unsigned char);

// The one of two overloads that the declared type names.
template <class T>
verified T overloaded(T x)
    ensures (result == x)
{
    return x;
}

template <class T>
verified T overloaded(T x, T y)
    ensures (result == x)
{
    return y;
}

template unsigned overloaded<unsigned>(unsigned);
template unsigned overloaded<unsigned>(unsigned, unsigned);

namespace numbers {
template <class T>
verified T qualified(T x)
    ensures (result == x + 1)
{
    return static_cast<T>(x + 1);
}

template <int N>
verified int bracketed()
    ensures (result == 4)
{
    return N;
}
} // namespace numbers

template unsigned char ::numbers::qualified(unsigned char);
template int(numbers::bracketed<(2 + 3)>)();

// A member of a class, and one of a class template.
class Kept {
    template <class T>
    verified T held(T x)
        ensures (result == 1u)
    {
        return x;
    }
};

template unsigned Kept::held(unsigned);

template <int N>
struct Counted {
    template <class T>
    verified int reached(T x)
        ensures (result == N)
    {
        return N + (x == N ? 1 : 0);
    }
};

template int Counted<4>::reached<int>(int);

int main() {
    return 0;
}
