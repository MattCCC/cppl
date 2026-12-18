// SPEC: CASE-011, CASE-013, CASE-014, CASE-015, CASE-016, VERIFIED-045, ERASE-016
// The named equality alone is consistent. The refutation needs the
// standing alternatives or a modular equality on the current path.
proof reflexive(unsigned x)
    proves (x == x)
{
    refl;
}

law outside_choice(unsigned x)
    expects ((x == 0u || x == 2u) && x == 1u)
    proves (x == 3u)
{
    assume choice : (x == 0u || x == 2u) && x == 1u;
    contradiction reflexive(x);
}

enum class Phase : unsigned { cold = 0u, ready = 1u, done = 2u };
law reachable_phase(Phase p)
    expects (p == Phase::cold || p == Phase::done)
    proves (Eq<Phase>(p, p))
{
    assume h : p == Phase::cold || p == Phase::done;
    cases p {
        Phase::cold => {
            refl;
        }

        omit Phase::ready by contradiction reflexive(0u);

        Phase::done => {
            refl;
        }

        omit unnamed by contradiction reflexive(0u);
    }
}

verified unsigned from_choice(unsigned x)
    expects (x == 0u || x == 2u)
    ensures (result == x)
{
    if (x == 1u) {
        contradiction reflexive(x);
        return 42u;
    }
    return x;
}

verified unsigned from_product(unsigned x, unsigned y)
    expects (1000003u * x == 1000003u * y)
    ensures (result == x)
{
    if (x != y) {
        contradiction reflexive(x);
        return 42u;
    }
    return x;
}

int main() {
    return from_choice(2u) == 2u && from_product(1u, 1u) == 1u ? 0 : 1;
}
