verified unsigned withdraw(unsigned balance, unsigned amount)
    ensures (result <= balance)
{
    return balance - amount;
}
