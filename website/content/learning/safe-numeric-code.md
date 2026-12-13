## Choose the arithmetic domain explicitly

Machine values have width, signedness and overflow rules. A mathematical integer has no fixed machine width. C++L’s proof-only `@Z` and `@N` express mathematical facts; they do not turn a native C++ addition into arbitrary-precision arithmetic.

## Check before computing

The following supported builtin pattern comes from `overflow_builtins.cpp`:

```cpp
verified int difference_or(int a, int b, int fallback)
    ensures (result == fallback || result == a - b)
{
    int difference = 0;
    if (__builtin_sub_overflow(a, b, &difference)) {
        return fallback;
    }
    return difference;
}
```

The builtin tells whether the exact subtraction is representable in the destination type. Only the successful path returns the computed value as the mathematical difference. The fallback path is explicit. Note that this contract does not distinguish an ordinary result equal to `fallback` from the failure case; choose an appropriate API if that distinction matters.

## Floating point is not real arithmetic

Binary floating point rounds. It has signed zeros and other special values, and compiler options can change assumptions about evaluation. The floating-point handbook lesson states the development fixture's target environment. Do not replace such values with reals in an argument about actual machine behavior.

## Done when

For each operation you can identify its representability requirement, the domain of its specification, and what happens when the operation cannot be represented. Keep boundary-value tests even when a contract verifies.
