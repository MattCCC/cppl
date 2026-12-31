// Twins of fixtures/ranged_cases.cpp, each claiming one thing past what the
// cases state; driven by negative/ranged_cases.sh.

// Nothing is stated of an amount from 400 to 499.
verified unsigned band_with_gap(unsigned amount)
    ensures ((amount < 100u ==> result == 1u) && (amount >= 100u && amount < 400u ==> result == 2u) &&
             (amount >= 500u && amount < 2000u ==> result == 3u) && (amount >= 2000u ==> result == 4u))
{
    if (amount < 100u) {
        return 1u;
    }
    if (amount < 500u) {
        return 2u;
    }
    return amount < 2000u ? 3u : 4u;
}

verified unsigned named_band_with_gap(unsigned amount)
    ensures (result >= 1u && result <= 4u)
{
    return band_with_gap(amount);
}

// The last range's band is past the claim.
verified unsigned band(unsigned amount)
    ensures ((amount < 100u ==> result == 1u) && (amount >= 100u && amount < 500u ==> result == 2u) &&
             (amount >= 500u && amount < 2000u ==> result == 3u) && (amount >= 2000u ==> result == 4u))
{
    if (amount < 100u) {
        return 1u;
    }
    if (amount < 500u) {
        return 2u;
    }
    return amount < 2000u ? 3u : 4u;
}

verified unsigned three_bands(unsigned amount)
    ensures (result <= 3u)
{
    return band(amount);
}

// Only the inside of the range is stated, so a value outside it has any share.
verified int share_inside(int value, int low, int high)
    ensures (value >= low && value < high ==> result == 10)
{
    if (value >= low && value < high) {
        return 10;
    }
    return 2;
}

verified int bounded_share_inside(int value, int low, int high)
    ensures (result >= 2 && result <= 10)
{
    return share_inside(value, low, high);
}

// The greater product reaches 30000.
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

verified int scaled_share_below(int value, int low, int high, int a)
    expects (a >= 0 && a <= 100)
    ensures (result >= 0 && result <= 29999)
{
    return scaled_share(value, low, high, a);
}

int main() {
    return static_cast<int>(named_band_with_gap(5u) + three_bands(5u)) + bounded_share_inside(1, 0, 2) +
           scaled_share_below(1, 0, 2, 0) - 12;
}
