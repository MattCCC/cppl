# Storage validity for borrowed views and unique owners

Accepted for C++L 1.2.0. VERIFIED-048 governs the caller's storage
obligation. STDMODEL-010, STDMODEL-012, STDMODEL-028, STDOBL-018 and
STDOBL-024 specify the library operations.

A string view can retain its length after its characters have expired.
A nonempty unique pointer can own an uninitialized scalar, for example
one created by `new unsigned`. In both cases the caller must establish
storage validity for the actual parameter. The body must also prove that
the particular read is in bounds or that the owner is nonempty.

## Borrowed characters

```cpp
verified char at(std::string_view text, std::size_t i)
    expects (readable(text) && i < text.size())
    ensures (result == result)
{
    return text[i];
}
```

The caller supplies the range. A verified forwarding call must name the
parameter whose grant it holds. Passing a second view with identical length
still requires its own grant. A use after revocation needs fresh evidence.
The bound is a separate kernel obligation on every path. The model grants
no right to write, infer a terminator, return the borrowed storage, or
extend its lifetime. Verified code may observe the length without inspecting
the backing characters.

The bridge checks the standard declaration, character type and traits.
As in [RFC 0020](0020-verified-containers-and-lifetime.md), the view
has a distinct model identity in claims and interfaces.

## Incoming unique owners

```cpp
verified unsigned read_or_zero(std::unique_ptr<unsigned> p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return 0u;
}
```

For a scalar owner with the standard default deleter, `readable(p)` permits
an empty handle. If present, the scalar must be live, initialized and
readable, and the owner must have authority to delete it. The Boolean
conversion and each dereference refer to the same parameter's presence
flag. Only the inhabited path can observe the scalar. The contract grants
no writes. The bridge rejects transfers or escapes it cannot track.
The existing local handle model continues to track moves and resets.

## Checking and erasure

A verified caller owes the grant for the view or transferred owner.
Unverified callers must meet the same preconditions. Existing kernel
obligations check the bound or presence on each path. Proof wrappers
for conjunctions containing capabilities capture by reference so that
Clang can resolve a move-only handle without copying it. The checks
erase without changing the C++ parameter, layout or calling convention.
