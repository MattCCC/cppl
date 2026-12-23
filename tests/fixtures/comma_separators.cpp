// SPEC: SPECEXPR-009, EXPR-020, SCHEMA-015
// Commas in clauses that are no built-in operator whose value is the whole
// proposition: each separates the elements of a list, is an operator of the
// program's own, or stands in an operand of a larger expression.

enum class Bit : unsigned { Zero = 0u, One = 1u };

template <typename First, typename Second> using FirstOf = First;

// An operator of the program is a call, whatever stands around it.
verified pure bool operator,(Bit left, Bit right)
    ensures (result == (left == right))
{
    return left == right;
}

verified Bit same(Bit a)
    ensures (result, a)
{
    return a;
}

verified Bit same_enclosed(Bit a)
    expects ((a, a))
    ensures (((result, a)))
{
    return a;
}

// Which operator the comma is, the arguments of the template decide.
template <typename T>
verified T kept(T value)
    ensures (value, result)
{
    return value;
}

verified pure unsigned larger(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return a > b ? a : b;
}

// The arguments of a call and of a template.
verified unsigned of_lists(unsigned a, unsigned b)
    ensures (result == larger(a, b))
    ensures (result >= static_cast<FirstOf<unsigned, int>>(a))
{
    return larger(a, b);
}

// The components of a measure.
verified unsigned drained(unsigned n)
    ensures (result == 0u)
    decreases (n, n)
{
    if (n == 0u) {
        return 0u;
    }
    return drained(n - 1u);
}

// Binders, and the operands of a formal equality.
law of_binders(unsigned n)
    proves (forall (unsigned a, unsigned b) { Eq<unsigned>(a + b, b + a) });

// The premises of a mathematical Law.
law of_premises(@Z a, @Z b)
    expects (a == @Z(0), b == @Z(0))
    proves (a == b);

// An operand: the value is that of `x`, and the quotient is defined.
law of_operands(unsigned x)
    expects ((0u, x) != 0u)
    proves ((1u / x, x) == (0u, x));

// The body of a function computes a value with the operator.
verified bool computed(bool a, bool b)
    ensures (result == b)
{
    return a, b;
}

pure bool stated(bool a, bool b) {
    return a, b;
}

int main() {
    const bool bits = same(Bit::One) == Bit::One && same_enclosed(Bit::Zero) == Bit::Zero && kept(Bit::One) == Bit::One;
    return bits && of_lists(1u, 2u) == 2u && drained(3u) == 0u && computed(false, true) && stated(false, true) ? 0 : 1;
}
