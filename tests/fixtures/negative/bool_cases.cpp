// A `bool` has the two cases `true` and `false`, each named once, each with its
// own fact. Accepted counterpart: fixtures/bool_cases.cpp.

pure bool flip(bool b) {
    return !b;
}

proof twice(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        true => {
            assume h : b;
            rewrite h;
            refl;
        }

        true => {
            assume h : b;
            rewrite h;
            refl;
        }
    }
}

proof missing(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        true => {
            assume h : b;
            rewrite h;
            refl;
        }
    }
}

proof swapped(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        true => {
            assume h : !b;
            rewrite h;
            refl;
        }

        false => {
            assume h : b;
            rewrite h;
            refl;
        }
    }
}

enum class Mode { on, off };

proof not_a_bool(Mode m)
    proves (m == m)
{
    cases m {
        true => {
            refl;
        }

        false => {
            refl;
        }
    }
}

proof binds_nothing(bool b)
    proves (b == b)
{
    cases b {
        true(v) => {
            refl;
        }

        false => {
            refl;
        }
    }
}

proof same(unsigned x)
    proves (x == x)
{
    refl;
}

// Nothing excludes `false` here, so it cannot be omitted.
proof reachable_omitted(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        true => {
            assume h : b;
            rewrite h;
            refl;
        }

        omit false by contradiction same(0u);
    }
}

int main() {
    return 0;
}
