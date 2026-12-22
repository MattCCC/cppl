// SPEC: LAW-001, LAW-002, LAW-003, FORALL-001, PROOF-003, PROOF-007,
// PROOF-012, PROOF-016, PROOFSRC-003, PROOFSRC-004, VERIFIED-045
// The argument of a universal following a premise is explicit. Each
// consumer must still account for every premise, in the original order.
law everywhere(unsigned a)
    expects (a == 0u)
    proves (forall (unsigned b) { a + b == b })
{
    assume z : a == 0u;
    rewrite z;
    refl;
}

proof instantiate_after_premise(unsigned a)
    proves (a == 0u ==> a + 8u == 9u)
{
    assume z : a == 0u;
    apply everywhere(a, 8u);
    exact z;
}

proof bind_instance(unsigned a)
    proves (a == 0u ==> a + 8u == 8u)
{
    assume z : a == 0u;
    let fact : Eq<unsigned>(a + 8u, 8u) = everywhere(a, 8u);
    exact fact;
}

law several(unsigned a)
    expects (a == 0u)
    proves (a == 0u && (a == 0u || a == 5u));

proof both(unsigned a)
    proves (a == 0u ==> a == 0u && (a == 0u || a == 5u))
{
    assume z : a == 0u;
    let fact : a == 0u && (a == 0u || a == 5u) = several(a);
    exact fact;
}

proof nested_steps(unsigned a, unsigned b)
    proves ((a == 0u ==> forall (unsigned i) { i == 2u ==> forall(unsigned j) { a + i + j == j + 2u } }) ==> a == 0u ==> a + 2u + b == b + 2u)
{
    assume h : a == 0u ==> forall (unsigned i) { i == 2u ==> forall(unsigned j) { a + i + j == j + 2u } };
    assume z : a == 0u;
    apply h(2u, b);
    exact z;
    refl;
}

proof preserve(unsigned a)
    proves (a == 0u ==> a + 8u == 8u)
{
    exact everywhere(a, 8u);
}

proof rewriter(unsigned a)
    proves (a == 0u ==> a + 8u == 8u)
{
    assume z : a == 0u;
    rewrite everywhere(a, 8u);
    refl;
}

proof conditional_identity(unsigned a)
    proves (a == 0u ==> forall (unsigned i) { a + i == i })
{
    assume z : a == 0u;
    rewrite z;
    refl;
}

verified unsigned branch(unsigned a)
    expects (a == 0u)
    ensures (result == a)
{
    if (a != 0u) {
        contradiction conditional_identity(a, 8u);
        return 999u;
    }
    return a;
}

proof retain_tail(unsigned x)
    proves (x == 0u ==> x + 7u == 7u)
{
    let claim : x == 0u ==> x + 7u == 7u = everywhere(x, 7u);
    exact claim;
}

law choose(unsigned x)
    expects (x == 0u)
    proves (x == 0u || x == 1u);

proof selected(unsigned x)
    proves (x == 0u ==> x == 0u || x == 1u)
{
    assume z : x == 0u;
    let choice : x == 0u || x == 1u = choose(x);
    exact choice;
}

// Only the first premise has evidence here. The second belongs to
// the proposition we bind, and must survive for the following apply.
proof keep_implication(unsigned a, unsigned b)
    proves ((a == 0u ==> b == 0u ==> a == b) ==> a == 0u ==> b == 0u ==> a == b)
{
    assume both_zero : a == 0u ==> b == 0u ==> a == b;
    assume first : a == 0u;
    let remaining : b == 0u ==> a == b = both_zero;
    assume second : b == 0u;
    apply remaining;
    exact second;
}

int main() {
    return branch(0u) != 0u;
}
