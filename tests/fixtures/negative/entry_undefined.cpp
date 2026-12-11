// SPEC: SPECEXPR-002, VERIFIED-031
// An entry value must be defined in the entry state (SPEC.md 11.4, Annex F.4).
// The divisor the function leaves is nonzero, but the one it was entered with
// may be zero, so `old(...)` dividing by it is not shown to be defined.
struct Ratio {
    unsigned value = 0u;
    unsigned divisor = 1u;
};

verified void reset(Ratio& ratio)
    ensures (old(ratio.value / ratio.divisor) >= 0u || ratio.value == 0u)
{
    ratio.value = 0u;
    ratio.divisor = 1u;
}

int main() {
    Ratio ratio;
    ratio.divisor = 0u;
    reset(ratio);
    return static_cast<int>(ratio.value);
}
