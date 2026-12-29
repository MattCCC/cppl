// What a template's arguments are deduced from: two values of one type, the
// size of an array, the argument of a class template, and nothing at all.

template <typename T>
verified T larger(T a, T b)
    ensures (result >= a && result >= b)
{
    return a < b ? b : a;
}

verified int true_larger_of_signed(int a, int b)
    ensures (result >= a && result >= b)
{
    return larger(a, b);
}

verified unsigned true_larger_of_unsigned(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return larger(a, b);
}

verified unsigned false_larger_is_the_first(unsigned a, unsigned b)
    ensures (result == a)
{
    return larger(a, b);
}

template <typename T, unsigned N>
verified unsigned size_of(const T (&)[N])
    ensures (result == N)
{
    return N;
}

verified unsigned true_size_of_an_array()
    ensures (result == 4u)
{
    const unsigned values[4] = {1u, 2u, 3u, 4u};
    return size_of(values);
}

verified unsigned false_size_of_an_array()
    ensures (result == 3u)
{
    const unsigned values[4] = {1u, 2u, 3u, 4u};
    return size_of(values);
}

template <typename T> struct Box {
    T value;
};

template <typename T>
verified T held_by(const Box<T>& box)
    ensures (result == box.value)
{
    return box.value;
}

verified unsigned true_member_of_a_class_template()
    ensures (result == 5u)
{
    Box<unsigned> box{5u};
    return box.value;
}

verified unsigned true_argument_of_a_class_template()
    ensures (result == 9u)
{
    Box<unsigned> box{9u};
    return held_by(box);
}

verified unsigned false_argument_of_a_class_template()
    ensures (result == 5u)
{
    Box<unsigned> box{9u};
    return held_by(box);
}

template <typename T>
verified T given_or_empty(T value = T{})
    ensures (result == value)
{
    return value;
}

verified unsigned true_default_is_the_empty_value()
    ensures (result == 0u)
{
    return given_or_empty<unsigned>();
}

verified unsigned false_default_is_one()
    ensures (result == 1u)
{
    return given_or_empty<unsigned>();
}

verified unsigned true_given_value_is_kept()
    ensures (result == 6u)
{
    return given_or_empty(6u);
}

template <typename T>
verified bool one_byte(T)
    ensures (result == (sizeof(T) == 1u))
{
    if constexpr (sizeof(T) == 1u) {
        return true;
    } else {
        return false;
    }
}

verified bool true_character_is_one_byte()
    ensures (result)
{
    return one_byte('a');
}

verified bool false_unsigned_is_one_byte()
    ensures (result)
{
    return one_byte(1u);
}
