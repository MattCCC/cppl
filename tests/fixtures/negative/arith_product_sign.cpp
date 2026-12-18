// SPEC: ARITH-006, ARITH-007. The guards include zero. Neither sign
// conclusion can be strict, even with a strictly positive factor.
#include <climits>

verified long long positive_product(long long amount, long long factor)
    expects (amount >= 0 && factor > 0 && amount <= LLONG_MAX / factor)
    ensures (result > 0)
{
    return amount * factor;
}

verified int negative_product(int amount, int factor)
    expects (amount <= 0 && factor > 0 && amount >= INT_MIN / factor)
    ensures (result < 0)
{
    return factor * amount;
}

int main() {
    return 0;
}
