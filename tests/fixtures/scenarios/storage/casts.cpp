// What a cast allows: `const_cast` a write only to an object that is not const,
// `reinterpret_cast` no read of an object as one of another type, a downcast
// only to what the object is ([expr.const.cast], [basic.lval]/11).
//
// SPEC: EXPR-024, CONSTRUCT-066, CONSTRUCT-067, DEFINEDBEHAVIOR-012, DEFINEDBEHAVIOR-017

namespace casts {

enum class Color : unsigned char { red, green, blue };

verified unsigned false_writes_a_const_object()
    ensures (result == 2u)
{
    const unsigned fixed = 1u;
    const_cast<unsigned&>(fixed) = 2u;
    return fixed;
}

verified unsigned false_reads_bits_as_another_type(float f)
    ensures (result == result)
{
    return reinterpret_cast<const unsigned&>(f);
}

verified unsigned false_address_as_a_number(unsigned n)
    ensures (result == 0u)
{
    return static_cast<unsigned>(reinterpret_cast<unsigned long long>(&n) % 8u);
}

verified unsigned true_cast_to_the_same_type(unsigned n)
    ensures (result == n)
{
    return static_cast<unsigned>(n);
}

verified unsigned true_enumerator_to_its_number()
    ensures (result == 2u)
{
    return static_cast<unsigned>(Color::blue);
}

// The underlying type is fixed, so any of its values may be held.
verified unsigned true_number_to_an_enumeration(unsigned char n)
    ensures (result == n)
{
    const Color c = static_cast<Color>(n);
    return static_cast<unsigned>(c);
}

verified bool false_number_is_an_enumerator(unsigned char n)
    ensures (result)
{
    const Color c = static_cast<Color>(n);
    return c == Color::red || c == Color::green || c == Color::blue;
}

verified bool true_any_number_but_zero_is_true(int n)
    expects (n != 0)
    ensures (result)
{
    return static_cast<bool>(n);
}

verified int true_truth_is_one(int n)
    expects (n != 0)
    ensures (result == 1)
{
    return static_cast<int>(static_cast<bool>(n));
}

verified int false_truth_keeps_the_number(int n)
    expects (n > 1)
    ensures (result == n)
{
    return static_cast<int>(static_cast<bool>(n));
}

// A function-style cast and a C cast are the same conversion.
verified unsigned true_other_spellings(int n)
    expects (n == -1)
    ensures (result == 510u)
{
    return static_cast<unsigned>(static_cast<unsigned char>(n)) + unsigned(static_cast<unsigned char>(n));
}

} // namespace casts
