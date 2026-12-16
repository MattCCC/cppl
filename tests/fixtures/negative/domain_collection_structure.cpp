// SPEC: CASE-007, INDUCT-004
// A collection is read by its observations alone: no provider gives it states or
// components, and it has no induction principle.
proof by_cases(@Seq<int> s)
    proves (Eq<bool>(true, true))
{
    cases s {
        some(x) => {
            refl;
        }

        none => {
            refl;
        }
    }
}

proof by_components(@Map<@Z, int> m)
    proves (Eq<bool>(true, true))
{
    decompose m {
        components(keys, values) => {
            refl;
        }
    }
}

proof by_induction(@Set<@N> s)
    proves (Eq<bool>(true, true))
{
    induction s;
}

int main() {
    return 0;
}
