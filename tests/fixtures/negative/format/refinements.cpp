// Out of layout: `cppl-format --check` refuses this unit. The `where` of a
// refinement belongs on the line of its base type where the declaration fits
// the column limit, and on the next line where it does not. None of these
// stands where it belongs (format/format_meaning.sh).

pure constexpr bool within(unsigned value, unsigned lowest, unsigned highest)
{
    return lowest <= value && value <= highest;
}

type Small = unsigned
    where (self < 10u&&self != 7u);

type Index(unsigned n)=unsigned
where
  (self<n) ;

type Digit = unsigned // of a decimal number
where(self<=9u);

type Reading = unsigned where (within(self, 10u, 100u) || within(self, 1000u, 2000u) && self != 1500u || self == 4000u || self == 4500u); // valid

type Calibrated(unsigned lowest, unsigned highest)=unsigned where(within(self,lowest,highest)&&within(highest,lowest,4000u));

verified unsigned after(Small value)
    ensures (result <= 10u)
{
    return value + 1u;
}

verified unsigned upto(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i;
}

verified unsigned digit(Digit value)
    ensures (result <= 9u)
{
    return value;
}

verified unsigned kept(const unsigned lowest, const unsigned highest, const Calibrated<lowest, highest> value)
    ensures (result <= highest)
{
    return value;
}

law read(Reading value)
    proves (within(value, 10u, 100u) || within(value, 1000u, 2000u) || value == 4000u || value == 4500u);

int main() {
    return after(3u) == 4u && upto(4u, 2u) == 2u && digit(9u) == 9u && kept(2u, 5u, 3u) == 3u ? 0 : 1;
}
