## Think in state transitions

A component can promise more than a return value. A counter has state, a limit and operations that move it between valid states. Specify the state before and after each operation; the contract of a mutating member can describe the normal-return state of its object.

## Establish state at construction

A constructor can give an object a predictable initial state. Its postcondition must follow the actual initialization order of C++, not the textual order of the initializer list. Make initialization explicit and avoid reading a field before its lifetime and value are established.

## Preserve a property on updates

The member-function fixture contains this pattern:

```cpp
struct Counter {
    unsigned value;
    unsigned limit;

    verified void bump()
        expects (value < limit)
        ensures (value <= limit)
    {
        value = value + 1u;
    }
};
```

The guard excludes wrapping on the increment. A stronger promise about the precise change would use entry-state facts such as `old(value)`. The example above proves only the bound it states; a caller must not infer unstated facts merely because it has seen the implementation.

## Include lifetime exits

A destructor can require a condition at destruction. Normal and modeled exceptional exits must account for the destructors that run. This is not a blanket claim of complete ownership checking or thread safety. The [implementation status](/docs/status/) defines the current boundary.

## Done when

You can list the initialization, update and destruction obligations separately, and identify the unverified entry points that might invalidate them.
