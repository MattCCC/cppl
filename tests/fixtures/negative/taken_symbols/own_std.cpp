// SPEC: DECLCOVER-031, STDOBL-043
// Functions the program defines in namespace std under the names of modeled
// ones. A model states what the library's own returns, so none is used for a
// function that is not the library's.
namespace std {

double fabs(double) {
    return -7.0;
}

int abs(int) {
    return 7;
}

template <class T>
const T& min(const T& a, const T&) {
    return a;
}

} // namespace std

verified bool nonnegative(double x)
    expects (x == x)
    ensures (result)
{
    return std::fabs(x) >= 0.0;
}

verified int magnitude(int n)
    expects (n > -100 && n < 100)
    ensures (result == n || result == -n)
{
    return std::abs(n);
}

verified int least(int x)
    ensures (result <= x)
{
    return std::min(100, x);
}
