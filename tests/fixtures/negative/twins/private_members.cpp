// Refused: `copied` returns what `first` holds, the five added to it included.
// SPEC: CLASS-008, CLASS-011, CONTRACT-011, VERIFIED-030
// An object whose class keeps its members private is copied, passed by value
// and handed on by reference as any other: each private member is a place of
// it, which only the functions of its class name.
class Account {
  public:
    verified Account(unsigned opened)
        ensures (balance == opened && fee == 0u) : balance(opened), fee(0u)
    {
    }

    verified unsigned held() const
        ensures (result == balance)
    {
        return balance;
    }

    verified void add(unsigned amount)
        expects (balance <= 1000u && amount <= 1000u)
        ensures (balance == old(balance) + amount && fee == old(fee))
    {
        balance = balance + amount;
    }

    verified void close()
        ensures (balance == 0u && fee == old(fee))
    {
        balance = 0u;
    }

  private:
    unsigned balance;
    unsigned fee;
};

// A copy is an object of its own: what is added to `first` afterwards is not in
// `second`.
verified unsigned copied(unsigned opened)
    expects (opened <= 100u)
    ensures (result == opened)
{
    Account first(opened);
    Account second = first;
    first.add(5u);
    return first.held();
}

verified unsigned closed_copy(Account account)
    ensures (result == 0u)
{
    account.close();
    return account.held();
}

verified unsigned closed_through(Account& account)
    ensures (result == 0u)
{
    account.close();
    return account.held();
}

verified unsigned closed_elsewhere(unsigned opened)
    ensures (result == 0u)
{
    Account account(opened);
    const unsigned left = closed_through(account);
    return left;
}

int main() {
    Account account(3u);
    const unsigned total = copied(7u) + closed_copy(account) + closed_elsewhere(4u) + account.held();
    return total == 10u && closed_through(account) == 0u ? 0 : 1;
}
