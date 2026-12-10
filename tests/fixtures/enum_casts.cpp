// An integer cast to a scoped enumeration (SPEC.md ARITH-008, 20.1).
//
// A scoped enumeration's underlying type is fixed, so it holds every value of
// that type, and a cast to it is the integral conversion to that type: an
// unsigned one reduces, a signed one owes that the value fits, in every mode.
// Each function is the accepted twin of a program in
// tests/fixtures/negative/enum_cast_*.cpp, refused by tests/negative/enum_casts.sh.

enum class Light : unsigned char { off = 0, dim = 1, on = 2 };
enum class Level : int { low = -1, mid = 0, high = 1 };

// SPEC: ARITH-008
// A value an enumerator has is that enumerator.
verified Light from_code(int code)
    expects (code == 2)
    ensures (result == Light::on)
{
    return static_cast<Light>(code);
}

// The underlying type is unsigned: the cast reduces modulo 256, and the
// enumeration holds the result although no enumerator names it.
verified Light reduced(unsigned code)
    expects (code == 257u)
    ensures (result == Light::dim)
{
    return static_cast<Light>(code);
}

// The underlying type is signed: a value it holds is kept.
verified Level level_of(long long raw)
    expects (raw >= -1 && raw <= 1)
    ensures (static_cast<int>(result) == raw)
{
    return Level(raw);
}

verified bool round_trip(int raw)
    ensures (result)
{
    return static_cast<int>(static_cast<Level>(raw)) == raw;
}

int main() {
    if (from_code(2) != Light::on || reduced(257u) != Light::dim) {
        return 1;
    }
    if (level_of(-1) != Level::low || !round_trip(-5)) {
        return 2;
    }
    return 0;
}
