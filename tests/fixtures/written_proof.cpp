// A Law discharged by evidence the author wrote, rather than by the compiler's
// own strategy (GRAMMAR.md 4, 5.1 - 5.3).

#include <iostream>

pure int identity(int x) {
    return x;
}

pure int twice_identity(int x) {
    return identity(identity(x));
}

law identity_returns_input(int x)
    proves (identity(x) == x);

proof identity_returns_input_holds(int x)
    proves (identity_returns_input(x))
{
    refl;
}

law identity_is_its_own_inverse(int x)
    proves (twice_identity(x) == x);

// The goal is not the one `identity_returns_input_holds` states, but the two
// are definitionally equal, so its evidence applies to this goal as well.
proof identity_is_its_own_inverse_holds(int x)
    proves (identity_is_its_own_inverse(x))
{
    apply identity_returns_input_holds;
}

law identity_returns_input_again(int x)
    proves (identity(x) == x);

// The same proposition, so the evidence is the goal's own.
proof identity_returns_input_again_holds(int x)
    proves (identity_returns_input_again(x))
{
    exact identity_returns_input_holds;
}

law identity_follows_its_argument(int x)
    expects (3 == x)
    proves (identity(3) == identity(x));

// The premise is not the goal, but each side of it has the normal form of the
// goal's side, so the evidence converts to the goal; the goal's right side
// mentions `x`, so it must be carried past the conversion's hole intact.
proof identity_follows_its_argument_holds(int x)
    proves (identity_follows_its_argument(x))
{
    assume same : 3 == x;
    exact same;
}

law identity_leads_to_its_argument(int x)
    expects (x == 3)
    proves (identity(x) == identity(3));

// The mirror image: here the premise's left side mentions `x`, and the
// conversion keeps that side while it rewrites the right, so it too must be
// carried past the hole intact.
proof identity_leads_to_its_argument_holds(int x)
    proves (identity_leads_to_its_argument(x))
{
    assume same : x == 3;
    exact same;
}

int main() {
    std::cout << twice_identity(41) << "\n";
    return 0;
}
