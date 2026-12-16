// SPEC: ARITH-013, ARITH-008. The computation fits long long on the
// supported ordinary targets, but the signed storage conversion does not.
#include <climits>
verified short wrong_narrowing()
    ensures (result == result)
{
    short x = SHRT_MAX;
    x += 1LL;
    return x;
}
int main() { return 0; }
