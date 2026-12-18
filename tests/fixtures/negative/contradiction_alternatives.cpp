// SPEC: CASE-011, CASE-013, CASE-014, CASE-015, CASE-016, VERIFIED-045, ERASE-016
// Each claimed contradiction has a witness. For the even multiplier,
// x = 0 and y = 2^31 give the same product modulo 2^32.
proof reflexive(unsigned x)
    proves (x == x)
{
    refl;
}

law outside_choice(unsigned x)
    expects ((x == 0u || x == 1u) && x == 1u)
    proves (x == 3u)
{
    assume choice : (x == 0u || x == 1u) && x == 1u;
    contradiction reflexive(x);
}

enum class Phase : unsigned { cold = 0u, ready = 1u, done = 2u };
law reachable_phase(Phase p)
    expects (p == Phase::ready || p == Phase::done)
    proves (Eq<Phase>(p, p))
{
    assume h : p == Phase::ready || p == Phase::done;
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
    expects (x == 0u || x == 1u)
    ensures (result == x)
{
    if (x == 1u) {
        contradiction reflexive(x);
        return 42u;
    }
    return x;
}

verified unsigned from_product(unsigned x, unsigned y)
    expects (1000002u * x == 1000002u * y)
    ensures (result == x)
{
    if (x != y) {
        contradiction reflexive(x);
        return 42u;
    }
    return x;
}

int main() {
    return 0;
}
