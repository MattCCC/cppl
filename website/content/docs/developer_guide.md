# Writing your first verified code

Start with a small function and a property that is important to your application. You do not need to verify your entire codebase at once.

## 1. Describe what a function promises

```cpp
verified unsigned withdraw(unsigned balance, unsigned amount)
    expects (amount <= balance)
    ensures (result == balance - amount)
{
    return balance - amount;
}
```

The caller must establish that there is enough money. The body must establish the stated result. Because the amount cannot exceed the balance, subtraction cannot wrap around to a huge unsigned value. In a real financial application use an appropriately sized integer representation of minor currency units, and validate external input.

A precondition is not a hidden runtime check. Ordinary C++ callers can violate it, so you need a proper checked boundary around untrusted inputs.

[Try preconditions](/playground/#expects) · [Learn postconditions](/docs/language/ensures/)

## 2. Carry facts between calls

```cpp
verified unsigned next(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return x + 1u;
}

verified void advance(unsigned& counter)
    expects (counter < 100u)
{
    counter = next(counter);
}
```

The caller's contract supplies the callee's precondition. A verified call can use checked contract information instead of rediscovering the same proof at every call site.

## 3. Give important values their own type

```cpp
type Percentage = int where (self >= 0 && self <= 100);
```

A refinement is a base C++ type plus a logical property. The verifier checks where the value enters the refinement. Use an ordinary guard or [explicit validation](/docs/language/validate/) when input comes from outside verified code.

## 4. Record what you need for a proof

Use [ghost state](/docs/language/ghost/) to remember values for reasoning without storing a runtime variable. Use [let](/docs/language/let/) in proof bodies to name intermediate propositions you have established. Use [loop invariants](/docs/language/invariant/) to carry a fact from one iteration to the next, and [decreases](/docs/language/decreases/) to establish termination where supported.

## 5. Read the result and keep testing

If verification fails, inspect the exact obligation. Check the input assumptions, machine arithmetic and which path reaches the failing statement. A missing proof is not always a counterexample. Do not add a trusted assumption simply to make the error disappear.

A successful proof establishes the specified property within its trust closure, not every requirement of the application. Keep tests for integration, I/O, performance and anything not covered by the contracts.

[Open the language handbook](/docs/language/) for syntax, code examples and interactive exercises.
