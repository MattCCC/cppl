// Operations of std::expected in verified bodies (SPEC.md Annex J.5,
// STDMODEL-005).
//
// An expected is one modeled value whose projection 0 is `has_value()`,
// projection 1 its value and projection 2 its error. Reading either owes its
// state where the path reads it; a construction or an assignment states the
// state and the payload it establishes, a new version of the value (TRUST.md
// TCB-LIB-012 to TCB-LIB-014). The refused counterparts are
// `negative/sum_error_of_value.cpp` and `negative/sum_value_of_error.cpp`.
#include <expected>

// SPEC: STDMODEL-005
// An error constructed from `std::unexpected` is the error read back.
verified int failed(int e)
    ensures (result == e)
{
    std::expected<unsigned, int> x = std::unexpected(e);
    if (x) {
        return 0;
    }
    return x.error();
}

// SPEC: STDMODEL-005
// A value, read through `*x` and `value()`.
verified unsigned succeeded(unsigned a)
    ensures (result == a + a)
{
    std::expected<unsigned, int> x = a;
    return *x + x.value();
}

// SPEC: STDMODEL-005
// Assigning an error replaces the value: afterwards the error is what holds,
// and the value it replaced is no longer readable.
verified int replaced(unsigned a, int e)
    ensures (result == e)
{
    std::expected<unsigned, int> x = a;
    x = std::unexpected(e);
    return x.error();
}

// SPEC: STDMODEL-005
// The state a parameter arrives in is the precondition's.
verified unsigned checked(std::expected<unsigned, int> x)
    expects (x.has_value())
    ensures (result == 1u)
{
    unsigned v = x.value();
    return 1u;
}

int main() {
    int failures = 0;
    failures += failed(3) == 3 ? 0 : 1;
    failures += succeeded(4u) == 8u ? 0 : 1;
    failures += replaced(4u, 5) == 5 ? 0 : 1;
    failures += checked(std::expected<unsigned, int>(6u)) == 1u ? 0 : 1;
    return failures;
}
