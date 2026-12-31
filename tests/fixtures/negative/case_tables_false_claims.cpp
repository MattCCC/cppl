// SPEC: VERIFIED-008
// The tables of fixtures/case_tables.cpp with a bound the case at 18 is past,
// which states 95, with the bound claimed where the switch may be off, of
// which the second table states nothing, with a bound the last product of
// the third is past, which reaches 80000, and with the argument of the first
// table's greatest result claimed past 18, where it is.
verified unsigned code(unsigned k)
    expects (k < 24u)
    ensures ((k == 0u ==> result == 11u) && (k == 1u ==> result == 48u) && (k == 2u ==> result == 85u) &&
             (k == 3u ==> result == 25u) && (k == 4u ==> result == 62u) && (k == 5u ==> result == 2u) &&
             (k == 6u ==> result == 39u) && (k == 7u ==> result == 76u) && (k == 8u ==> result == 16u) &&
             (k == 9u ==> result == 53u) && (k == 10u ==> result == 90u) && (k == 11u ==> result == 30u) &&
             (k == 12u ==> result == 67u) && (k == 13u ==> result == 7u) && (k == 14u ==> result == 44u) &&
             (k == 15u ==> result == 81u) && (k == 16u ==> result == 21u) && (k == 17u ==> result == 58u) &&
             (k == 18u ==> result == 95u) && (k == 19u ==> result == 35u) && (k == 20u ==> result == 72u) &&
             (k == 21u ==> result == 12u) && (k == 22u ==> result == 49u) && (k == 23u ==> result == 86u))
{
    return k == 0u ? 11u : k == 1u ? 48u : k == 2u ? 85u : k == 3u ? 25u : k == 4u ? 62u : k == 5u ? 2u :
           k == 6u ? 39u : k == 7u ? 76u : k == 8u ? 16u : k == 9u ? 53u : k == 10u ? 90u : k == 11u ? 30u :
           k == 12u ? 67u : k == 13u ? 7u : k == 14u ? 44u : k == 15u ? 81u : k == 16u ? 21u : k == 17u ? 58u :
           k == 18u ? 95u : k == 19u ? 35u : k == 20u ? 72u : k == 21u ? 12u : k == 22u ? 49u : 86u;
}

verified unsigned bounded_too_tightly(unsigned k)
    expects (k < 24u)
    ensures (result < 95u)
{
    return code(k);
}

verified unsigned switched(unsigned k, bool on)
    expects (k < 24u)
    ensures (on ==> ((k == 0u ==> result == 11u) && (k == 1u ==> result == 48u) && (k == 2u ==> result == 85u) &&
                    (k == 3u ==> result == 25u) && (k == 4u ==> result == 62u) && (k == 5u ==> result == 2u) &&
                    (k == 6u ==> result == 39u) && (k == 7u ==> result == 76u) && (k == 8u ==> result == 16u) &&
                    (k == 9u ==> result == 53u) && (k == 10u ==> result == 90u) && (k == 11u ==> result == 30u) &&
                    (k == 12u ==> result == 67u) && (k == 13u ==> result == 7u) && (k == 14u ==> result == 44u) &&
                    (k == 15u ==> result == 81u) && (k == 16u ==> result == 21u) && (k == 17u ==> result == 58u) &&
                    (k == 18u ==> result == 95u) && (k == 19u ==> result == 35u) && (k == 20u ==> result == 72u) &&
                    (k == 21u ==> result == 12u) && (k == 22u ==> result == 49u) && (k == 23u ==> result == 86u)))
{
    return code(k);
}

verified unsigned bounded_when_off(unsigned k, bool on)
    expects (k < 24u)
    ensures (result <= 95u)
{
    return switched(k, on);
}

verified unsigned scaled(unsigned k, unsigned a, bool on)
    expects (k < 8u && a <= 100u)
    ensures (on ==> ((k == 0u ==> result == 1u * a * a) && (k == 1u ==> result == 2u * a * a) &&
                    (k == 2u ==> result == 3u * a * a) && (k == 3u ==> result == 4u * a * a) &&
                    (k == 4u ==> result == 5u * a * a) && (k == 5u ==> result == 6u * a * a) &&
                    (k == 6u ==> result == 7u * a * a) && (k == 7u ==> result == 8u * a * a)))
{
    return (k + 1u) * a * a;
}

verified unsigned scaled_too_tightly(unsigned k, unsigned a, bool on)
    expects (k < 8u && a <= 100u && on)
    ensures (result <= 79999u)
{
    return scaled(k, a, on);
}

verified unsigned greatest_past(unsigned k)
    expects (k < 24u)
    ensures (result >= 19u)
{
    if (code(k) == 95u) {
        return k;
    }
    return 19u;
}

int main() {
    return static_cast<int>(bounded_too_tightly(0u) + bounded_when_off(0u, false) +
                            scaled_too_tightly(0u, 1u, true) + greatest_past(0u));
}
