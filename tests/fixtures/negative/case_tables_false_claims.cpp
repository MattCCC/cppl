// SPEC: VERIFIED-008
// The table of fixtures/case_tables.cpp with a bound its case at 18 is past:
// that case states 95.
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

int main() {
    return static_cast<int>(bounded_too_tightly(0u));
}
