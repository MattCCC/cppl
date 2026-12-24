// SPEC: TEMPLATE-001, CONTRACT-006
// A contract of a template is a claim about each instance, and an instance may
// be wrong where another is right.
#include <type_traits>

template <typename T>
verified T true_identity(T value)
    ensures (result == value)
{
    return value;
}

template <typename T>
verified bool false_next_is_greater(T value)
    ensures (result == true)
{
    return static_cast<T>(value + 1) > value;
}

template <unsigned N>
verified unsigned true_constant()
    ensures (result == N)
{
    return N;
}

template <unsigned N>
verified unsigned true_below(unsigned x)
    expects (N != 0u)
    ensures (result < N)
{
    return x % N;
}

template <typename T>
verified unsigned true_by_type(T)
    ensures (result == 1u || result == 2u)
{
    if constexpr (std::is_signed_v<T>) {
        return 1u;
    } else {
        return 2u;
    }
}

template <typename... Ts>
verified unsigned true_pack_size(Ts...)
    ensures (result == sizeof...(Ts))
{
    return static_cast<unsigned>(sizeof...(Ts));
}

template <typename T> struct Holder {
    T value;

    verified T true_get() const
        ensures (result == value)
    {
        return value;
    }
};

template <> struct Holder<bool> {
    bool value;

    verified bool false_get_is_the_general_one() const
        ensures (result == value)
    {
        return !value;
    }
};

unsigned uses() {
    const Holder<unsigned> a{1u};
    const Holder<bool> b{true};
    return true_identity(1u) + static_cast<unsigned>(true_identity('a')) + static_cast<unsigned>(true_identity(-1)) +
           static_cast<unsigned>(false_next_is_greater(1u)) + true_constant<0u>() + true_constant<4294967295u>() +
           true_below<1u>(5u) + true_below<7u>(5u) + true_by_type(1) + true_by_type(1u) + true_pack_size() +
           true_pack_size(1, 2u, 'c') + a.true_get() + static_cast<unsigned>(b.false_get_is_the_general_one());
}
