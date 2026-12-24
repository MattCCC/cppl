// Each contract is true at `unsigned char` and false at `int`, and each template
// is instantiated at both. Accepting one would mean that an instantiation was
// taken for checked because another of the same template was.
template <class T>
verified T true_first(T x)
    ensures (result == x)
{
    return static_cast<T>(static_cast<unsigned char>(x));
}

template unsigned char true_first(unsigned char);
template int true_first(int);

template <class T>
verified T false_first(T x)
    ensures (result == x)
{
    return static_cast<T>(static_cast<unsigned char>(x));
}

template int false_first(int);
template unsigned char false_first(unsigned char);

template <class T>
verified T beside_a_call(T x)
    ensures (result == x)
{
    return static_cast<T>(static_cast<unsigned char>(x));
}

template int beside_a_call(int);

struct Kept {
    template <class T>
    verified T held(T x)
        ensures (result == x)
    {
        return static_cast<T>(static_cast<unsigned char>(x));
    }
};

template unsigned char Kept::held(unsigned char);
template int(Kept::held)(int);

int main() {
    return beside_a_call(static_cast<unsigned char>(0));
}
