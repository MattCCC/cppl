// SPEC: CASE-003 CASE-004 CASE-006 CASE-017
// A `bool` splits into the cases `true` and `false`: the `true` arm knows the
// subject holds, the `false` arm that it does not. The refused counterparts are
// in `fixtures/negative/bool_cases.cpp`, driven by `e2e/bool_cases.sh`.

#include <cstdio>

pure bool flip(bool b) {
    return !b;
}

proof flip_twice(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        true => {
            assume h : b;
            rewrite h;
            refl;
        }

        false => {
            assume h : !b;
            rewrite h;
            refl;
        }
    }
}

// The arms may stand in any order.
proof flip_twice_reversed(bool b)
    proves (flip(flip(b)) == b)
{
    cases b {
        false => {
            assume h : !b;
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

// A case the context excludes is omitted by its contradiction.
proof flipped_when_set(bool b)
    proves (b ==> flip(b) == false)
{
    assume given : b;
    cases b {
        true => {
            assume h : b;
            rewrite h;
            refl;
        }

        omit false by contradiction given;
    }
}

// The subject is any Boolean expression, a comparison included.
proof flip_of_comparison(int x)
    proves (flip(x < 3) == !(x < 3))
{
    cases x < 3 {
        true => {
            assume h : x < 3;
            rewrite h;
            refl;
        }

        false => {
            assume h : !(x < 3);
            rewrite h;
            refl;
        }
    }
}

proof same(unsigned x)
    proves (x == x)
{
    refl;
}

// A split on a runtime path: the precondition excludes `false`.
verified unsigned when_set(bool flag)
    expects (flag)
    ensures (result == 1u)
{
    cases flag {
        true => {
        }

        omit false by contradiction same(0u);
    }
    return flag ? 1u : 0u;
}

int main() {
    std::printf("%u\n", when_set(true));
    return 0;
}
