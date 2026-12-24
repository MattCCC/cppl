// A term whose template arguments hold a comma is the one term it is written
// as, and the Law has to hold at it: its premise fails at the first pair, and
// the second pair is another than the one the proof states.
#include <type_traits>

law ordered(unsigned x, unsigned y)
    expects (x < y)
    proves (x != y);

proof five_and_four()
    proves (std::integral_constant<unsigned, 5u>::value != 4u)
{
    exact ordered(std::integral_constant<unsigned, 5u>::value, 4u);
}

proof four_and_four()
    proves (std::integral_constant<unsigned, 4u>::value != 4u)
{
    exact ordered(std::integral_constant<unsigned, 3u>::value, 4u);
}

int main() {
    return 0;
}
