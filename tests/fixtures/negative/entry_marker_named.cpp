// SPEC: WORD-001, WORD-007
// $ol is the name the analysis text gives a postcondition's old(...), so a
// program cannot declare it, nor write the form under that name.
template <class T> const T& $ol(const T& value) {
    return value;
}

verified void bump(unsigned& x)
    expects (x < 10u)
    ensures (x == $ol(x) + 1u)
{
    x = x + 1u;
}

int main() {
    unsigned value = 0u;
    bump(value);
    return static_cast<int>(value);
}
