// SPEC: REFINE-015, TEMPLATE-001, ARITH-003, ARITH-005, ARITH-008.
type Index(unsigned n) = unsigned where (self < n);

constexpr unsigned limit(unsigned n) {
    unsigned char byte{250};
    byte += n;
    if (byte < 10)
        byte <<= 1;
    byte /= 3;
    return unsigned{byte} + 1u;
}

constexpr unsigned mixed(int n) {
    n /= 1073741824u;
    return static_cast<unsigned>(n) + 1u;
}

template <unsigned N, unsigned B = limit(N)> using Slot = Index<B>;
template <int N, unsigned B = mixed(N)> using Part = Index<B>;

static_assert(limit(10u) == 3u && limit(20u) == 5u && mixed(-1) == 4u);

constexpr unsigned stride(unsigned n) {
    unsigned count{1};
    if (n /= 2u; n > 3u)
        count += 1u;
    else
        count += 2u;
    for (; unsigned left = n; --n) {
        if (left == 2u)
            continue;
        count += left;
    }
    for (;;) {
        if (unsigned excess = count - 2u)
            return excess;
        break;
    }
    return count;
}

template <unsigned N, unsigned B = stride(N)> using Steps = Index<B>;
static_assert(stride(8u) == 8u && stride(4u) == 2u);

verified unsigned step_sum(Steps<8u> a, Steps<4u> b)
    ensures (result < 9u && result == a + b)
{
    return a + b;
}

verified unsigned steps()
    ensures (result == 8u)
{
    return step_sum(7u, 1u);
}

verified unsigned bounded(Slot<10u> i, Slot<20u> j, Part<-1> k)
    ensures (result < 10u && result == i + j + k)
{
    return i + j + k;
}

verified unsigned boundary()
    ensures (result == 9u)
{
    return bounded(2u, 4u, 3u);
}

int main() {
    return boundary() == 9u && steps() == 8u ? 0 : 1;
}
