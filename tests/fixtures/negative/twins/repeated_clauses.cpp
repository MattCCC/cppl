// SPEC: CONTRACT-024
// The twin of repeated_clauses.cpp: the second postcondition of pick claims a
// result above b, which the path that returns b does not give.
// Repeated 'expects' and 'ensures' clauses (SPEC.md CONTRACT-024): the clauses
// of one kind mean their conjunction in source order, every reader of the
// contract sees each of them, and they erase completely.
#include <iostream>

struct Account {
    int balance;
};

verified int pick(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result > b)
{
    if (a > b) {
        return a;
    }
    return b;
}

// The second precondition is defined only where the first holds, and the
// second postcondition only where every precondition does.
verified unsigned quotient(unsigned x, unsigned y)
    expects (y != 0u)
    expects (x / y >= 1u)
    ensures (result == x / y)
    ensures (result >= 1u)
{
    return x / y;
}

// Entry values are available in every postcondition.
verified void withdraw(Account& account, int amount)
    expects (amount >= 0)
    expects (amount <= account.balance)
    ensures (account.balance == old(account.balance) - amount)
    ensures (account.balance >= 0)
{
    account.balance -= amount;
}

// A caller owes every precondition and is given every postcondition.
verified int at_least(int x)
    expects (x > 1)
    ensures (result >= x)
    ensures (result >= 1)
{
    return pick(x, 1);
}

struct Gauge {
    unsigned level;

    verified Gauge(unsigned start)
        expects (start < 100u)
        expects (start > 0u)
        ensures (level == start)
        ensures (level < 100u) : level(start) {}

    verified unsigned headroom() const
        expects (level < 100u)
        ensures (result == 100u - level)
        ensures (result > 0u)
    {
        return 100u - level;
    }
};

template <typename T>
verified T bounded(T value, T limit)
    expects (limit > 0)
    expects (value < limit)
    ensures (result == value)
    ensures (result < limit)
{
    return value;
}

// A declaration carries the contract; the definition inherits it.
verified unsigned halve(unsigned x)
    expects (x % 2u == 0u)
    expects (x < 1000u)
    ensures (result + result == x)
    ensures (result < 500u);

unsigned halve(unsigned x) {
    return x / 2u;
}

int main() {
    Account account{10};
    withdraw(account, 4);
    Gauge gauge(7u);
    std::cout << pick(3, 2) + quotient(9u, 3u) + at_least(2) + account.balance + gauge.headroom() + bounded(3, 5) +
                     halve(8u)
              << "\n";
    return 0;
}
