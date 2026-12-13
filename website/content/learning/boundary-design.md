## Treat external values as untrusted

JSON, files, network responses and ordinary C++ callers can provide values that violate refinements. A refinement adds a compile-time predicate, not a new protected runtime representation. At boundaries, establish the predicate before using it.

## Two different approaches

The development fixture `runtime_validation.cpp` distinguishes ordinary path reasoning from explicit runtime validation. Here is the latter pattern:

```cpp
type Percentage = int where (self >= 0 && self <= 100);

verified int validated_percentage(int raw)
    ensures (result >= 0 && result <= 100)
{
    if (validate<Percentage>(raw)) {
        Percentage p = raw;
        return p;
    }
    return 0;
}
```

The check remains at runtime. A successful validation supplies membership in `Percentage` for the relevant value on that path. The fallback is an explicit application decision; in a real API you may prefer returning an error instead of silently choosing zero.

An ordinary condition such as `raw >= 0 && raw <= 100` may instead establish the refinement statically on the successful branch. Both approaches retain the ordinary runtime behavior that their source actually expresses.

## Facts have lifetimes

Do not treat validation as a permanent authorization token. A subsequent write or an unknown call can change a value. A check on the old state does not establish a predicate about a different state. Recheck after mutation when needed, and keep aliases and trust boundaries visible.

## Done when

You can point to the exact place where input becomes eligible for the refinement and explain what happens on both success and failure. See the [refinement guide](/guides/refinements-and-validation/) for the larger picture.
