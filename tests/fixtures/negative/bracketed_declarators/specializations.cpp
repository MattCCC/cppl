// An explicit specialization whose arguments hold brackets states the contract
// its own body has to keep, and a caller knows that contract and no other.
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
    return 2;
}

template <>
verified int chosen<static_cast<int>(3)>()
    ensures (result == 6)
{
    return 3;
}

template <>
verified int chosen<int{4}>()
    ensures (result == 7)
{
    return 4;
}

template <>
verified int chosen<(5)>()
    ensures (result == 8)
{
    return 8;
}

// `chosen<5>()` is 8, as its specialization states, and never 5.
verified int as_the_template_states()
    ensures (result == 5)
{
    return chosen<5>();
}

int main() {
    return chosen<1>() + chosen<2>() + chosen<3>() + chosen<4>() + as_the_template_states();
}
