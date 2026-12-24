// Verified pure functions whose bodies the formal core does not unfold -- a
// loop, branches, a measured recursion -- applied in contract clauses as the
// value each one's checked contract characterizes (SPEC.md SPECEXPR-006).

#include <cstdint>

// A loop with a measure, characterized by what it returns for each exponent.
verified pure std::int64_t power_of_three(int k)
    ensures ((k < 0 || k > 4 ==> result == 1) && (k == 0 ==> result == 1) && (k == 1 ==> result == 3) &&
             (k == 2 ==> result == 9) && (k == 3 ==> result == 27) && (k == 4 ==> result == 81))
{
    std::int64_t power = 1;
    if (k >= 0 && k <= 4) {
        for (int step = 0; step < k; ++step)
            invariant (step >= 0 && step <= k && k <= 4 && (step == 0 ==> power == 1) && (step == 1 ==> power == 3) &&
                       (step == 2 ==> power == 9) && (step == 3 ==> power == 27) && (step == 4 ==> power == 81))
            decreases (static_cast<unsigned>(k - step))
        {
            power *= 3;
        }
    }
    return power;
}

// A precondition, owed wherever an application is evaluated.
verified pure int countdown(int n)
    expects (n >= 0 && n <= 100)
    ensures (result == n)
{
    int left = n;
    int counted = 0;
    while (left > 0)
        invariant (left >= 0 && left <= 100 && counted + left == n)
        decreases (static_cast<unsigned>(left))
    {
        --left;
        ++counted;
    }
    return counted;
}

// Branches, and a contract that leaves the value open between two.
verified pure int some_even(int x)
    ensures (result == 0 || result == 2)
{
    int chosen = 0;
    if (x > 0) {
        chosen = 2;
    }
    return chosen;
}

// A recursion descending a measure.
verified pure unsigned down_to_zero(unsigned n)
    expects (n <= 50u)
    ensures (result == n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return down_to_zero(n - 1u) + 1u;
}

// Calls of characterized functions only, so characterized too.
verified pure int counted_twice(int n)
    expects (n >= 0 && n <= 50)
    ensures (result == n + n)
{
    const int once = countdown(n);
    const int again = countdown(n);
    return once + again;
}

// Declared before a contract applying it, and defined after: that contract
// is stated once this one is established.
verified pure int counted_later(int n)
    expects (n >= 0 && n <= 100)
    ensures (result == n);

verified int uses_later(int n)
    expects (n >= 0 && n <= 100)
    ensures (result == counted_later(n));

verified int uses_later(int n)
    expects (n >= 0 && n <= 100)
    ensures (result == counted_later(n))
{
    return n;
}

verified pure int counted_later(int n)
    expects (n >= 0 && n <= 100)
    ensures (result == n)
{
    int total = 0;
    for (int step = 0; step < n; ++step)
        invariant (step >= 0 && step <= n && n <= 100 && total == step)
        decreases (static_cast<unsigned>(n - step))
    {
        ++total;
    }
    return total;
}

// The value a call returns is the value the clause applies at equal
// arguments.
verified std::int64_t scaled(std::int64_t value, int k)
    expects (value >= 0 && value <= 1000 && k >= 0 && k <= 4)
    ensures (result == value * power_of_three(k))
{
    return value * power_of_three(k);
}

// A call's value is the application's, though the contract allows two.
verified int even_again(int x)
    ensures (result == some_even(x))
{
    return some_even(x);
}

// What a callee's postcondition states of its application is the caller's.
verified std::int64_t scaled_twice(std::int64_t value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * power_of_three(2))
{
    return scaled(value, 2);
}

// Two applications at equal arguments are one value, whatever it is.
verified int same_choice(int a, int b)
    expects (a == b)
    ensures (result == a && some_even(a) == some_even(b))
{
    return a;
}

// Applied only where its precondition holds.
verified int guarded_count(int n)
    ensures (n >= 0 && n <= 100 ==> result == countdown(n))
{
    if (n >= 0 && n <= 100) {
        return n;
    }
    return 0;
}

// A precondition applying one is supposed on entry and owed at each call.
verified int within(int n)
    expects (n >= 0 && n <= 100 && countdown(n) < 50)
    ensures (result == n && result < 50)
{
    return n;
}

verified int call_within()
    ensures (result == 7)
{
    return within(7);
}

// An application's argument may be another application.
verified std::int64_t nested()
    ensures (result == power_of_three(countdown(2)))
{
    return 9;
}

verified unsigned echoed(unsigned n)
    expects (n <= 50u)
    ensures (result == down_to_zero(n))
{
    return n;
}

verified int doubled_count(int n)
    expects (n >= 0 && n <= 50)
    ensures (result == counted_twice(n))
{
    return n + n;
}

int main() {
    if (scaled(4, 3) != 108 || scaled_twice(5) != 45 || same_choice(3, 3) != 3) {
        return 1;
    }
    if (guarded_count(12) != 12 || guarded_count(-4) != 0 || call_within() != 7 || nested() != 9) {
        return 1;
    }
    if (echoed(9u) != 9u || doubled_count(21) != 42 || power_of_three(5) != 1 || even_again(3) != 2) {
        return 1;
    }
    return down_to_zero(6u) == 6u && counted_twice(4) == 8 && uses_later(17) == 17 && counted_later(3) == 3 ? 0 : 1;
}
