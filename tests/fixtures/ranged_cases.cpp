// Contracts stating one case per range of a value, and cases whose premises
// `&&` and `||` connect (SPEC.md VERIFIED-008, CASE-015). Driven by
// e2e/ranged_cases.sh; negative/ranged_cases.sh refuses the twins in
// fixtures/negative/ranged_cases_claims.cpp.
//
// A caller knows a band only case by case, and the path decides none of the
// cases: where the amount lies among the literals the cases compare it with
// settles each of them, and an unknown bound is settled by whether each part of
// a premise holds. Each function is the accepted twin of a false claim.

// SPEC: VERIFIED-008
verified unsigned band(unsigned amount)
    ensures ((amount < 100u ==> result == 1u) && (amount >= 100u && amount < 500u ==> result == 2u) &&
             (amount >= 500u && amount < 2000u ==> result == 3u) &&
             (amount >= 2000u && amount < 9000u ==> result == 4u) && (amount >= 9000u ==> result == 5u))
{
    if (amount < 100u) {
        return 1u;
    }
    if (amount < 500u) {
        return 2u;
    }
    if (amount < 2000u) {
        return 3u;
    }
    return amount < 9000u ? 4u : 5u;
}

// Every band is one of the five, whichever range the amount lies in.
verified unsigned named_band(unsigned amount)
    ensures (result >= 1u && result <= 5u)
{
    return band(amount);
}

// The band rests on the amount, and a later step uses its bound.
verified unsigned fee(unsigned amount)
    expects (amount <= 1000000u)
    ensures (result >= 10u && result <= 50u)
{
    return band(amount) * 10u;
}

// A signed value about zero, with one value singled out between two ranges.
verified int direction(int value)
    ensures ((value < -1 ==> result == -2) && (value == -1 ==> result == -1) &&
             (value >= 0 && value <= 1 ==> result == 0) && (value > 1 ==> result == 2))
{
    if (value < -1) {
        return -2;
    }
    if (value == -1) {
        return -1;
    }
    return value > 1 ? 2 : 0;
}

verified int steps_taken(int value)
    ensures (result >= -2 && result <= 2)
{
    return direction(value);
}

// SPEC: CASE-015
// Bounds that are unknown themselves: each part of the premises is decided.
verified int share(int value, int low, int high)
    ensures ((value >= low && value < high ==> result == 10) && (value < low || value >= high ==> result == 2))
{
    if (value >= low && value < high) {
        return 10;
    }
    return 2;
}

verified int bounded_share(int value, int low, int high)
    ensures (result >= 2 && result <= 10)
{
    return share(value, low, high);
}

// Connected premises whose cases state products: a bound on them needs each
// case supposed as a premise of its own, once each part is decided, since
// arithmetic alone does not bound a product it meets inside a conclusion.
verified int scaled_share(int value, int low, int high, int a)
    expects (a >= 0 && a <= 100)
    ensures ((value >= low && value < high ==> result == 3 * a * a) &&
             (value < low || value >= high ==> result == 2 * a * a))
{
    if (value >= low && value < high) {
        return 3 * a * a;
    }
    return 2 * a * a;
}

verified int bounded_scaled_share(int value, int low, int high, int a)
    expects (a >= 0 && a <= 100)
    ensures (result >= 0 && result <= 30000)
{
    return scaled_share(value, low, high, a);
}

int main() {
    if (named_band(0u) != 1u || named_band(99u) != 1u || named_band(100u) != 2u || named_band(1999u) != 3u ||
        named_band(8999u) != 4u || named_band(4294967295u) != 5u) {
        return 1;
    }
    if (fee(500u) != 30u || fee(1000000u) != 50u) {
        return 2;
    }
    if (steps_taken(-2147483647 - 1) != -2 || steps_taken(-1) != -1 || steps_taken(0) != 0 || steps_taken(1) != 0 ||
        steps_taken(2) != 2) {
        return 3;
    }
    if (bounded_share(5, 5, 6) != 10 || bounded_share(6, 5, 6) != 2 || bounded_share(4, 5, 6) != 2 ||
        bounded_share(5, 6, 5) != 2) {
        return 4;
    }
    if (bounded_scaled_share(5, 5, 6, 100) != 30000 || bounded_scaled_share(6, 5, 6, 100) != 20000 ||
        bounded_scaled_share(5, 5, 6, 0) != 0) {
        return 5;
    }
    return 0;
}
