// SPEC: WORD-015, CLASS-004, LAW-005, LOOP-001, TEMPLATE-001
// What template arguments, attributes, `decltype` and `explicit` hold in
// parentheses or braces is no part of the declarator a contract is stated on,
// and that declarator's name may stand in parentheses of its own. A class or a
// namespace whose head holds such brackets is a scope like any other. Every
// contract here is proven; negative/bracketed_declarators/ states the same
// declarations with a false one each.

constexpr int two() {
    return 2;
}

template <int N> struct Is {
    using type = int;
};

template <bool B, class T, class U> struct If {
    using type = T;
};

template <class T, class U> struct If<false, T, U> {
    using type = U;
};

// Return types.
verified Is<(2)>::type parenthesized(int x)
    ensures (result == x)
{
    return x;
}

verified Is<two()>::type called(int x)
    ensures (result == x)
{
    return x;
}

verified Is<int{2}>::type braced(int x)
    ensures (result == x)
{
    return x;
}

verified Is<static_cast<int>(2)>::type cast(int x)
    ensures (result == x)
{
    return x;
}

verified If<(sizeof(int) > 2), int, long>::type compared(int x)
    ensures (result == x)
{
    return x;
}

verified decltype(two()) declared(int x)
    ensures (result == x)
{
    return x;
}

verified auto trailing(int x) -> Is<two()>::type
    ensures (result == x)
{
    return x;
}

// The arguments of an explicit specialization, whose own contract holds.
template <int N>
verified int chosen()
    ensures (result == N)
{
    return N;
}

template <>
verified int chosen<(2)>()
    ensures (result == 5)
{
    return 5;
}

template <>
verified int chosen<static_cast<int>(3)>()
    ensures (result == 6)
{
    return 6;
}

template <>
verified int chosen<int{4}>()
    ensures (result == 7)
{
    return 7;
}

verified int every_choice()
    ensures (result == 19)
{
    return chosen<1>() + chosen<2>() + chosen<3>() + chosen<4>();
}

// Names in parentheses, and attributes after a name.
using Number = int;

verified int(enclosed)(int x)
    ensures (result == x)
{
    return x;
}

verified int((enclosed_twice))(int x)
    ensures (result == x)
{
    return x;
}

verified Number(of_a_named_type)(int x)
    ensures (result == x)
{
    return x;
}

verified int marked [[nodiscard]] (int x)
    ensures (result == x)
{
    return x;
}

// A constructor that is explicit under a condition.
struct Held {
    int value;

    explicit(sizeof(int) == 4) verified Held(int v)
        ensures (this->value == v)
        : value(v)
    {}
};

// Heads of namespaces and classes.
namespace [[deprecated("replaced")]] old {
verified int inside(int x)
    ensures (result == x)
{
    return x;
}
} // namespace old

namespace __attribute__((visibility("default"))) shown {
    verified int inside(int x)
        ensures (result == x)
    {
        return x;
    }
} // namespace shown

struct alignas(8) Aligned {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return value;
    }
};

struct __attribute__((aligned(8))) Attributed {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return value;
    }
};

struct [[deprecated("replaced")]] Replaced {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return value;
    }
};

template <int N> struct Base {};

struct Derived : Base<(3 + 2)>, private Is<int{7}> {
    int value;

    verified int get() const
        ensures (result == value)
    {
        return value;
    }
};

// `invariant (true) {} ;` is a clause, a body and an empty statement: no
// declaration names a keyword.
verified unsigned waits(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u)
        invariant (true)
    {
    };
    return n;
}

int main() {
    const int sum = parenthesized(1) + called(1) + braced(1) + cast(1) + compared(1) + declared(1) + trailing(1);
    const int named = enclosed(1) + enclosed_twice(1) + of_a_named_type(1) + marked(1) + shown::inside(1);
    const int held = Held(1).value + Aligned{1}.get() + Attributed{1}.get();
    return (sum - 7) + (every_choice() - 19) + (named - 5) + (held - 3) + static_cast<int>(waits(0u));
}
