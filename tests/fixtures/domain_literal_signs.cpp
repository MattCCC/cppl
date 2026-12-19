// SPEC: CXXTYPE-005, CXXTYPE-006, CXXTYPE-012, CXXTYPE-014, ARITH-008.
// The operand of an explicit lift is an ordinary C++ expression.
law machine_negation()
    proves (@Z(-1u) == @Z(0u - 1u));
law machine_negative_is_natural()
    proves (@N(-1ull) == 18446744073709551615ull);
law unsigned_boundary()
    proves (@Z(-9223372036854775808ull) == 9223372036854775808ull);
law machine_negated_max()
    proves (@Z(-18446744073709551615ull) == 1);
law signed_operand()
    proves (@Z(-42) == -42);
law zero_operand()
    proves (@N(-0u) == 0);

// An operand of a mathematical operator is interpreted at that domain.
law exact_top()
    proves (@Z(18446744073709551615ull) == 18446744073709551615ull);
law beyond_signed()
    proves (@Z(9223372036854775807ll) + 1 == 9223372036854775808ull);
law exact_negation()
    proves (-@Z(18446744073709551615ull) == -18446744073709551615ull);
law nested_signs()
    proves (@Z(18446744073709551615ull) == -(-18446744073709551615ull));
law large_key(@Map<@N, unsigned> m)
    expects (contains(m, 18446744073709551615ull))
    proves (at(m, @N(-1ull)) == at(m, 18446744073709551615ull));

verified unsigned wrapped()
    ensures (@Z(result) == @Z(-1u))
{
    return -1u;
}

int main() {
    return wrapped() != 0u - 1u || -18446744073709551615ull != 1ull;
}
