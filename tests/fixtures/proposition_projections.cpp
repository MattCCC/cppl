// SPEC: PROOFSRC-001, PROOFSRC-002, PROOFSRC-003, PROOFSRC-004, PROOF-007
// Each projection retains the premises on its path, in the order encountered.
law split(unsigned x)
    expects (x < 2u)
    proves (x <= 1u && (x == 0u || x == 1u));
proof first(unsigned x)
    proves (x < 2u ==> x <= 1u)
{
    assume h : x < 2u;
    apply split(x);
    exact h;
}
proof second(unsigned x)
    proves (x < 2u ==> x == 0u || x == 1u)
{
    assume h : x < 2u;
    apply split;
    exact h;
}
proof both(unsigned x)
    proves ((x == 1u && x < 5u && x < 7u) ==> x < 5u)
{
    assume h : x == 1u && x < 5u && x < 7u;
    apply h;
}
proof forward(unsigned a, unsigned b)
    proves ((a == 0u <==> b == 1u) ==> a == 0u ==> b == 1u)
{
    assume h : a == 0u <==> b == 1u;
    assume p : a == 0u;
    apply h;
    exact p;
}
proof reverse(unsigned a, unsigned b)
    proves ((a == 0u <==> b == 1u) ==> b == 1u ==> a == 0u)
{
    assume h : a == 0u <==> b == 1u;
    assume p : b == 1u;
    apply h;
    exact p;
}
proof higher(unsigned x)
    proves (((forall(unsigned y){ y == x ==> y == 0u }) && x < 6u) ==> x == 0u)
{
    assume h : (forall(unsigned y){ y == x ==> y == 0u }) && x < 6u;
    apply h;
    refl;
}
law lifted(unsigned x)
    expects ((x == 0u && x == 0u) ==> x == 1u)
    proves (x == 0u ==> x == 1u);
law equivalence(unsigned x, unsigned y)
    expects ((x == 1u <==> y == 2u) && y == 2u)
    proves (x == 1u);
proof guarded_direction(unsigned a, unsigned b)
    proves ((a < 8u ==> (a == 0u <==> b == 1u)) ==> a < 8u ==> b == 1u ==> a == 0u)
{
    assume relation : a < 8u ==> (a == 0u <==> b == 1u);
    assume bound : a < 8u;
    assume value : b == 1u;
    apply relation;
    exact bound;
    exact value;
}
proof infer_right(unsigned a)
    proves ((forall(unsigned b) { b == 7u && b == 8u }) ==> a == 8u)
{
    assume h : forall(unsigned b) { b == 7u && b == 8u };
    apply h;
}
proof projected_pair(unsigned a)
    proves ((a == 1u && (a < 7u && a < 9u)) ==> a < 7u && a < 9u)
{
    assume h : a == 1u && (a < 7u && a < 9u);
    apply h;
}
int main() {
    return 0;
}
