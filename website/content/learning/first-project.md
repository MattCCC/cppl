## Choose a small property

Start with a pure calculation, not your networking stack. A balance must not underflow when a withdrawal is permitted. The following function expresses that rule in the same file as the implementation. This example follows the upstream developer guide.

```cpp
verified unsigned withdraw(unsigned balance, unsigned amount)
    expects (amount <= balance)
    ensures (result == balance - amount)
{
    return balance - amount;
}
```

The caller owes `amount <= balance`; the implementation owes the subtraction and the result. Without the precondition, unsigned subtraction is defined to wrap, which may be legal C++ but wrong business logic.

## Build and inspect

Follow the [installation guide](/docs/install/). Save the function in `withdraw.cpp` and compile a translation unit:

```sh
cppl --cppl-version
cppl -std=c++20 -c withdraw.cpp -o withdraw.o
```

The second command is a local compiler invocation, not an online simulation. It does not link an executable. Keep the compiler version, compilation flags and any verification report with the result. A successful native compilation of ordinary C++ is not a proof.

## Connect to real input

A public API receives values from code that may not be verified. Check the balance before calling the function; a contract does not automatically add a runtime guard. Keep an ordinary failure path and tests for it. In a verified caller, the successful branch can supply the needed fact.

## Experiment

Try the precondition and postcondition lessons below. Remove or weaken a premise only after understanding which obligation it supplies. Then change `return balance - amount;` to `return balance;` and consider balance 10, amount 3. The second version cannot satisfy the original result contract.

## Done when

You can explain which fact is owed by the caller, which one is owed by the implementation, and why the test `withdraw(10, 3) == 7` is useful but not the entire proof. Continue to the [language handbook](/docs/language/).
