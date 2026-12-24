// What is declared in a namespace or a class whose head holds brackets is read
// and checked as anywhere else: a contract, a Law, and a refinement at the value
// that enters it.
namespace [[deprecated("replaced")]] old {
verified int inside(int x)
    ensures (result == x)
{
    return 0;
}

law one_value(int x)
    proves (x == 0);

type Positive = int where (self > 0);

verified int entering(int x)
    ensures (result == x)
{
    Positive kept = x;
    return kept;
}
} // namespace old

namespace __attribute__((visibility("default"))) shown {
verified int inside(int x)
    ensures (result == x)
{
    return 0;
}
} // namespace shown

struct alignas(8) Aligned {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return 0;
    }
};

struct __attribute__((aligned(8))) Attributed {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return 0;
    }
};

struct [[deprecated("replaced")]] Replaced {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return 0;
    }
};

template <int N>
struct Base {};

struct Derived : Base<(3 + 2)>, private Base<int{7}> {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return 0;
    }
};

int main() {
    return shown::inside(0) + Aligned{0}.get() + Attributed{0}.get();
}
