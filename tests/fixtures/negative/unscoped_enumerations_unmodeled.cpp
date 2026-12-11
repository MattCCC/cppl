// SPEC: ARITH-008, DECLCOVER-007
// Casts to an unscoped enumeration whose values are not computed are refused
// by name: one whose enumerators are all 0, which C++17 gives the value 0
// alone, and one whose declaration does not show whether its underlying type
// is fixed. The accepted counterpart is `fixtures/unscoped_enumerations.cpp`.

enum Zero { nothing };
enum [[nodiscard]] Marked { first, second };

verified Zero only_zero(int code)
    expects (code == 0)
    ensures (static_cast<int>(result) == 0)
{
    return static_cast<Zero>(code);
}

verified Marked marked(int code)
    expects (code == 1)
    ensures (static_cast<int>(result) == 1)
{
    return static_cast<Marked>(code);
}

int main() {
    return 0;
}
