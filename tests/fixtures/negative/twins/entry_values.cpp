// SPEC: VERIFIED-031
// The twin of entry_values.cpp: swap claims that the first member keeps its
// entry value, which the body replaces with the second's.
// `old(e)` in a postcondition is `e` read in the function's entry state (SPEC.md
// 11.4): a reference parameter's value, a member of the object a reference
// parameter designates and a member of the implicit object, each as the call
// found it, whatever the body writes. A caller instantiates it at the arguments
// it passed, as they stood before the call. A by-value parameter's entry value
// is the value it was passed, whatever the body does to its own copy. A visible
// function named `old` is still called by its qualified name.
#include <cstdio>

pure unsigned old(unsigned v) {
    return v + 100u;
}

verified void increment(int& x)
    expects (x >= 0 && x < 1000)
    ensures (x == old(x) + 1)
{
    x = x + 1;
}

// Two reference parameters may designate one object, so a swap through two of
// them leaves neither known (SPEC.md VERIFIED-039). Two members of one object
// are distinct storage.
struct Pair {
    int first = 0;
    int second = 0;
};

verified void swap(Pair& pair)
    ensures (pair.first == old(pair.first) && pair.second == old(pair.first))
{
    const int was = pair.first;
    pair.first = pair.second;
    pair.second = was;
}

// Swapping twice restores both: each call's entry values are its caller's
// argument before that call.
verified void swap_twice(Pair& pair)
    ensures (pair.first == old(pair.first) && pair.second == old(pair.second))
{
    swap(pair);
    swap(pair);
}

verified int incremented_twice(int start)
    expects (start >= 0 && start < 100)
    ensures (result == start + 2)
{
    int value = start;
    increment(value);
    increment(value);
    return value;
}

struct Account {
    int balance = 0;

    verified void deposit(int amount)
        expects (amount >= 0 && amount <= 1000 && balance >= 0 && balance <= 1000000)
        ensures (balance == old(balance) + amount && balance >= old(balance))
    {
        balance += amount;
    }

    verified void withdraw(int amount)
        expects (amount >= 0 && amount <= balance)
        ensures (balance + amount == old(balance))
    {
        balance -= amount;
    }
};

verified void credit(Account& account, int amount)
    expects (amount >= 0 && amount <= 1000 && account.balance >= 0 && account.balance <= 1000000)
    ensures (account.balance == old(account.balance) + amount)
{
    account.balance = account.balance + amount;
}

// A by-value parameter's entry value is what it was passed.
verified int restored(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == old(n) && result == n)
{
    n = n + 5;
    return n - 5;
}

// An entry value is any specification expression over the entry state, an
// exact integer among them, and one may stand under a quantifier.
verified void raise_first(int (&cells)[2])
    expects (cells[0] >= 0 && cells[0] < 1000)
    ensures (cells[0] == old(cells[0]) + 1 && cells[1] == old(cells[1]) &&
             forall (int k) { k == cells[0] ==> k == old(cells[0]) + 1 } &&
             exists (int j) { j == old(cells[1]) && cells[1] == j } &&
             @Z(cells[0]) == old(@Z(cells[0]) + 1))
{
    cells[0] = cells[0] + 1;
}

// A recursive call and a call in a loop are each instantiated at the
// arguments they pass, as they stand before that call.
verified void count_down(unsigned& x)
    expects (x < 100u)
    ensures (x == 0u && old(x) >= x)
    decreases (x)
{
    if (x > 0u) {
        x = x - 1u;
        count_down(x);
    }
}

verified void step(unsigned& x)
    expects (x < 1000u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

verified unsigned thrice(unsigned start)
    expects (start < 100u)
    ensures (result == start + 3u)
{
    unsigned value = start;
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u && value == start + i)
        decreases (3u - i)
    {
        step(value);
        i = i + 1u;
    }
    return value;
}

// An override owes the base's postcondition at the same entry values, and a
// call dispatched through the base is instantiated at the arguments it passes.
namespace {

struct Stepper {
    virtual ~Stepper() = default;

    verified virtual void advance(unsigned& x) const
        expects (x < 10u)
        ensures (x == old(x) + 1u)
    {
        x = x + 1u;
    }
};

struct Bounded : Stepper {
    verified void advance(unsigned& x) const override
        expects (x < 20u)
        ensures (x == old(x) + 1u && old(x) < 20u)
    {
        x = x + 1u;
    }
};

} // namespace

verified unsigned advanced(const Stepper& stepper, unsigned start)
    expects (start < 5u)
    ensures (result == start + 1u)
{
    unsigned value = start;
    stepper.advance(value);
    return value;
}

// An entry value's operations are defined in the entry state: the divisor is
// nonzero when the function is entered, whatever it leaves.
struct Ratio {
    unsigned value = 0u;
    unsigned divisor = 1u;
};

verified void divide_once(Ratio& ratio)
    expects (ratio.divisor != 0u)
    ensures (ratio.value == old(ratio.value / ratio.divisor) && ratio.divisor == 0u)
{
    ratio.value = ratio.value / ratio.divisor;
    ratio.divisor = 0u;
}

// `::old` names the function above, which the postcondition calls.
verified unsigned qualified(unsigned& x)
    expects (x < 10u)
    ensures (result == ::old(x) && x == old(x))
{
    return old(x);
}

int main() {
    int value = 41;
    increment(value);
    Pair pair;
    pair.first = 1;
    pair.second = 2;
    swap(pair);
    swap_twice(pair);
    Account account;
    account.deposit(30);
    account.withdraw(10);
    credit(account, 5);
    int cells[2] = {7, 9};
    raise_first(cells);
    unsigned small = 3u;
    unsigned countdown = 7u;
    count_down(countdown);
    const Bounded bounded;
    Ratio ratio;
    ratio.value = 9u;
    ratio.divisor = 3u;
    divide_once(ratio);
    std::printf("%d %d %d %d %d %d %d %d %u %u %u %u %u\n", value, pair.first, pair.second, incremented_twice(3),
                account.balance, restored(4), cells[0], cells[1], qualified(small), countdown, thrice(4u),
                advanced(bounded, 2u), ratio.value);
    return 0;
}
