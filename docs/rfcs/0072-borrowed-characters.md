# Character views in verified functions

Accepted for C++L 1.2.0. STDMODEL-010, STDMODEL-012, STDMODEL-016,
VERIFIED-048 and STDOBL-018 give the rules.

A view can retain a length after its character storage has expired. Even a
successful bound check then says nothing about whether a character can be
read. Reuse the capability of a borrowed range from [RFC 0020](0020-verified-containers-and-lifetime.md).
Keep a separate model identity for the character view in claims and interfaces.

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
No object layout enters the proof. The actual C++ view passes by value and
all checks erase. An unverified caller remains responsible for the stated
preconditions. Rejecting every view would lose ordinary bounded reads.
Granting reads on the basis of size alone would admit dangling views.
