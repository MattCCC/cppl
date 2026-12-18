// SPEC: FLOAT-001, FLOAT-003, EXPR-015, COVERAGE-012
// A floating value C++ selects by a condition, compiled with
// `-ffp-contract=off`. The core selects between integers only, so each path of a
// body returns its own value; a statement that computes a `?:` -- a declaration,
// an assignment, an update, a call or a return -- is lowered once per arm, with
// what the arm evaluates owed on that path alone; and where an operation reads
// one, in a condition or a contract, it is taken on each arm. The refused
// counterparts are `negative/floating_selections.cpp`, driven by
// `negative/floating_selections.sh`.

#include <cstdio>

verified double branched(bool b)
    ensures (result >= 1.0 && result <= 2.0)
{
    if (b) {
        return 1.0;
    }
    return 2.0;
}

verified double chosen(bool b)
    ensures (result == (b ? 1.0 : 2.0))
{
    return b ? 1.0 : 2.0;
}

// One arm is an integer, converted as the other is written.
verified float mixed(bool b)
    ensures (result >= 0.5f && result <= 1.0f)
{
    return b ? 1 : 0.5f;
}

verified double capped(double x)
    expects (x > 0.5)
    ensures (result > 0.25)
{
    const double kept = x > 1.0 ? 1.0 : x;
    return kept;
}

// The division is evaluated, and owed, only where its divisor is bounded.
verified double inverse(double x)
    ensures (result >= 0.0 && result <= 2.0)
{
    return x > 0.5 && x < 2.0 ? 1.0 / x : 0.0;
}

verified double accumulated(bool b, bool c)
    ensures (result >= 0.75 && result <= 1.5)
{
    double total = 0.5;
    total += b ? 0.25 : (c ? 0.5 : 1.0);
    return total;
}

verified int truncated(bool b)
    ensures (result == 1 || result == 6)
{
    int n = 3;
    n *= b ? 0.5 : 2.0;
    return n;
}

verified double passed(bool b)
    ensures (result > 0.25)
{
    return capped(b ? 0.75 : 2.0);
}

// As an operand of a condition, with no path of its own.
verified int tested(bool b, double x)
    ensures (result == ((b ? x : 1.0) > 0.0 ? 1 : 0))
{
    if ((b ? x : 1.0) > 0.0) {
        return 1;
    }
    return 0;
}

verified double selected_in_a_loop(double x)
    expects (x > 0.0)
    ensures (result > 0.0)
{
    double last = 1.0;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (last > 0.0 && i <= 3u)
    {
        last = i == 1u ? x : 2.0;
    }
    return last;
}

// SPEC: FLOAT-003, GHOST-001, GHOST-002. The second declarator
// reads the selected version of the first, including its sign.
verified unsigned ghost_choices(bool b, bool c)
    ensures (result == 1u)
{
    ghost float selected_first = b ? 1.0f : -2.0f, selected_next = b ? selected_first : (c ? -selected_first : 1.0f);
    ghost double selected_copy{b ? 1.0 : 2.0};
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u && selected_next > 0.0f && selected_copy >= 1.0)
    {
        ++i;
    }
    return i;
}

verified int ghost_reciprocal(double x)
    ensures (result == 7)
{
    ghost double selected_inverse = x > 0.5 && x < 2.0 ? 1.0 / x : 0.0;
    return 7;
}

int main() {
    if (ghost_choices(true, false) != 1u || ghost_choices(false, true) != 1u || ghost_choices(false, false) != 1u ||
        ghost_reciprocal(0.0) != 7 || ghost_reciprocal(1.0) != 7) {
        return 1;
    }
    std::printf("%.2f %.2f %.2f %.2f\n", branched(true), branched(false), chosen(true), chosen(false));
    std::printf("%.2f %.2f %.2f %.2f %.2f %.2f\n", static_cast<double>(mixed(true)), static_cast<double>(mixed(false)),
                capped(3.0), capped(0.75), inverse(1.0), inverse(4.0));
    std::printf("%.2f %.2f %.2f %d %d\n", accumulated(true, true), accumulated(false, true), accumulated(false, false),
                truncated(true), truncated(false));
    std::printf("%.2f %.2f %d %d %.2f\n", passed(true), passed(false), tested(true, -1.0), tested(false, -1.0),
                selected_in_a_loop(5.0));
    return 0;
}
