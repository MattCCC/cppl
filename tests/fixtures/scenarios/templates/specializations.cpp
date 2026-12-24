// Which body a call runs is decided by the arguments of the template: an
// explicit or a partial specialization is another function or class, and what is
// proven of the primary template says nothing of it.
//
// SPEC: TEMPLATE-001, TEMPLATE-003, CONSTRUCT-132, CONSTRUCT-133

namespace specializations {

template <class T>
verified unsigned size_class(T)
    ensures (result == 0u)
{
    return 0u;
}
template <>
verified unsigned size_class<long long>(long long)
    ensures (result == 1u)
{
    return 1u;
}

template <unsigned N> struct Bound {
    static constexpr unsigned value = N;
};
template <> struct Bound<3u> {
    static constexpr unsigned value = 100u;
};

template <class T> struct Traits {
    static constexpr bool is_pointer = false;
};
template <class T> struct Traits<T*> {
    static constexpr bool is_pointer = true;
};

verified unsigned true_primary(int n)
    ensures (result == 0u)
{
    return size_class(n);
}

verified unsigned true_specialization(long long n)
    ensures (result == 1u)
{
    return size_class(n);
}

verified unsigned false_specialization_is_the_primary(long long n)
    ensures (result == 0u)
{
    return size_class(n);
}

verified unsigned true_value_of_the_primary()
    ensures (result == 2u)
{
    return Bound<2u>::value;
}

verified unsigned true_value_of_the_specialization()
    ensures (result == 100u)
{
    return Bound<3u>::value;
}

verified unsigned false_value_of_the_specialization()
    ensures (result == 3u)
{
    return Bound<3u>::value;
}

verified bool true_partial_specialization()
    ensures (result)
{
    return Traits<int*>::is_pointer && !Traits<int>::is_pointer;
}

// A branch that `if constexpr` discards is no part of the function.
template <class T>
verified unsigned width_of(T)
    ensures (result == sizeof(T) * 8u)
{
    if constexpr (sizeof(T) == 1u) {
        return 8u;
    } else if constexpr (sizeof(T) == 2u) {
        return 16u;
    } else {
        return static_cast<unsigned>(sizeof(T)) * 8u;
    }
}

verified unsigned true_chosen_branch(unsigned char c, short s, unsigned n)
    ensures (result == 56u)
{
    return width_of(c) + width_of(s) + width_of(n);
}

template <class T>
verified unsigned wrong_width_of(T)
    ensures (result == sizeof(T) * 8u)
{
    if constexpr (sizeof(T) == 1u) {
        return 8u;
    } else {
        return 32u;
    }
}

verified unsigned true_wrong_width_not_used(unsigned char c)
    ensures (result == 8u)
{
    return wrong_width_of(c);
}

// The sum of a pack, and a pack of none.
template <class... Ts>
verified unsigned sum(Ts... parts)
    ensures (result == (0u + ... + parts))
{
    return (0u + ... + parts);
}

verified unsigned true_sum_of_three(unsigned n)
    expects (n < 100u)
    ensures (result == n + 3u)
{
    return sum(n, 1u, 2u);
}

verified unsigned true_sum_of_none()
    ensures (result == 0u)
{
    return sum();
}

verified unsigned false_sum_drops_the_last(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    return sum(n, 1u, 2u);
}

// A default argument belongs to the call, a default template argument to the
// name.
template <class T = unsigned, T Step = 2>
verified T stepped(T n, T by = Step)
    expects (n >= 0 && n < 100 && by >= 0 && by < 100)
    ensures (result == n + by)
{
    return n + by;
}

verified unsigned true_default_arguments(unsigned n)
    expects (n < 100u)
    ensures (result == n + 2u)
{
    return stepped(n);
}

verified int true_other_type_and_step(int n)
    expects (n >= 0 && n < 90)
    ensures (result == n + 5)
{
    return stepped<int, 5>(n);
}

verified int false_other_type_same_step(int n)
    expects (n >= 0 && n < 90)
    ensures (result == n + 2)
{
    return stepped<int, 5>(n);
}

} // namespace specializations
