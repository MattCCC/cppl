// SPEC: REFINE-015, ARITH-003, ARITH-008. The intermediate sum
// wraps on storage before promotion for the next operation.
type Index(unsigned n) = unsigned where (self < n);
constexpr unsigned limit(unsigned n) {
    unsigned char byte{250};
    byte += n;
    byte /= 3;
    return unsigned{byte} + 1u;
}
template <unsigned N, unsigned B = limit(N)> using Slot = Index<B>;
static_assert(limit(10u) == 2u);
verified Slot<10u> too_large() {
    return 2u;
}
constexpr unsigned stride(unsigned n) {
    unsigned count{1};
    if (n /= 2u; n > 3u)
        count += 1u;
    else
        count += 2u;
    while (unsigned left = n) {
        --n;
        if (left != 2u)
            count += left;
    }
    return count;
}
template <unsigned N, unsigned B = stride(N)> using Steps = Index<B>;
static_assert(stride(4u) == 4u);
verified Steps<4u> outside_steps() {
    return 4u;
}
int main() {
    return 0;
}
