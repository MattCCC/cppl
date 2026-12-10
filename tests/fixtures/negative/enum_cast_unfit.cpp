// SPEC: ARITH-008
// A value the signed underlying type may not hold: twin of level_of. The cast
// is the conversion to `int`, which owes that it fits.
enum class Level : int { low = -1, mid = 0, high = 1 };

verified Level level_of(long long raw)
    ensures (static_cast<int>(result) == raw)
{
    return Level(raw);
}
