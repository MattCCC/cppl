verified unsigned withdraw(unsigned balance, unsigned amount)
    expects (amount <= balance)
    ensures (result <= balance)
{
    return balance - amount;
}
