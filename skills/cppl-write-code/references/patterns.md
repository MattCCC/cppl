# Small C++L patterns

These examples follow the C++L 1.2.1 developer guide and README. They are
illustrations, not bundled proof certificates. Recheck them with your actual
compiler before relying on them; consult `STATUS.md` for build-specific support.

## Contract on a runtime function

```cpp
verified unsigned clamp(unsigned x)
    ensures (result <= 10u)
{
    if (x <= 10u) {
        return x;
    }
    return 10u;
}
```

This proves a bound, not that every possible intended clamping algorithm is
correct. If the requirement also says values within the range are unchanged,
express and prove that property too using supported contract syntax.

## Real precondition and normal result

```cpp
verified unsigned withdraw(unsigned balance, unsigned amount)
    expects (amount <= balance)
    ensures (result == balance - amount)
{
    return balance - amount;
}
```

The caller owes `amount <= balance`. For unverified callers or input from a
network, database or file, use explicit C++ validation. Never rely on an erased
`expects` to reject invalid input at runtime. Unsigned subtraction would wrap
if an invalid call bypassed the precondition.

## A Law with explicit evidence

```cpp
pure unsigned identity(unsigned x)
{
    return x;
}

law identity_returns_input(unsigned x)
    proves (identity(x) == x);

proof identity_returns_input_holds(unsigned x)
    proves (identity_returns_input(x))
{
    refl;
}
```

Functions use `ensures`; Laws and proof declarations use `proves`. Use a Law
for a proposition and a proof for evidence, not a second runtime computation.

## Refinement declaration

```cpp
type Percentage = int where (self >= 0 && self <= 100);
```

A crossing into this type owes its membership predicate. Check the applicable
conversion, validation and erasure rules in the developer guide before use.
The representation is the base C++ type; it is not a mandatory runtime wrapper.

## Negative check

In a temporary copy of the `clamp` example, change only its last `return 10u;`
to `return 11u;`. The altered implementation violates its unchanged guarantee.
A supported verifier must refuse the postcondition. A parse error, missing
compiler or unrelated include error is not successful negative verification.

## Commands

Use actual project include paths, macros, target and language flags. These
examples assume the source is standalone and the installed build supports the
commands, as documented in the developer guide section 18.4.

```sh
cppl --cppl-version
cppl check -std=c++20 example.cpp
cppl prove -std=c++20 example.cpp
cppl explain -std=c++20 example.cpp
cppl -std=c++20 -c example.cpp -o example.o --cppl-trust-report
```

`check`/`prove`/`explain` do not emit native objects. For machine-readable trust
reports use the documented `--cppl-emit-trust-report=<file>` on the real compile,
not on those read-only commands. Use isolated output paths.
