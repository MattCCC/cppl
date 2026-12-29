# The exception object a handler takes by reference

Accepted for C++L 1.2.0. EXCEPTCONCUR-008 and EXCEPTCONCUR-009 specify the
form; EXCEPTCONCUR-001 and EXCEPTCONCUR-007 remain how the object is made and
which handlers it reaches.

A verified body could throw an integer and read it in a handler, and nothing
more of an exception than that:

```cpp
struct Error {
    unsigned code;
};

verified unsigned read(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    try {
        throw Error{n};
    } catch (const Error& error) {
        return error.code + 1u;
    }
    return 0u;
}
```

The `throw` was refused, since a braced list was a value only where it
initialized a local, and so was the handler, since the object a reference
designates was storage no body followed. A handler of a base class was
entered only as one of two routes, although C++ decides that it catches.

## The object thrown

A `throw` whose operand is a braced list of a class, `T{...}`, binds each
member of the list as a local's initializer binds it, in the order C++
evaluates them, and throws the object those members make. A
member of a refined type owes its predicate there, and a class whose
destruction runs code of the program stays refused, as before.

## The handler that follows it

A handler whose parameter is a reference to a class object, and whose block
names it, follows the exception object member by member, as a body follows a
local of that class: one place for each scalar member, at any depth.

- Where the `throw` states the object and the handler catches it for certain,
  each place holds what the `throw` gave that member. A handler naming a base
  holds the members of that base.
- Otherwise each place holds a value no fact describes: the exception of a
  call, whose `throw` the body does not see, and a handler entered as one of
  two routes.
- A write through a reference that is not `const` writes the place, and a
  call handed the object by reference reads and writes it as it does a local.

A handler that names nothing, or does not name its parameter, forms no place
and is entered as before.

## Which handler catches

A handler of a class catches an object of a class derived from it where the
handler's class is an unambiguous public base, which is what [except.handle]
states. An implementation decides this where every class on the way is defined
and no base on it is virtual; then the handler is entered for certain and
those after it are not reached. A private or ambiguous base does not catch,
and a virtual base is not decided, so in both the handler stays one of two
routes and no claim may rest on either.

## Thrown again

A rethrow `throw;` throws the exception the innermost handler around it
caught. Where that handler follows the object, the object thrown again holds
what the handler's places hold at the rethrow: written through the handler
that names its class, the whole object; written through a handler of a base,
the object with that base's members replaced. A handler outside reads those
values.

## One object, one handler

Two handlers must not follow one exception object at once, since a write
through one would leave the other's places stale. That can happen only where
a handler that follows its object is still running and the same exception is
thrown again inside it, so two forms are refused by name:

- a rethrow inside a `try` block of a handler that follows the object, whose
  own handlers would take that object;
- a handler that follows its object, standing inside the block of another
  that does, where nothing states what was thrown: a call there may throw the
  outer handler's exception again.

A handler inside another that catches an object a `throw` there states is a
different object and is followed.

## Limits

- A class object caught by value is refused: it is copied by a constructor.
- A class with a member this implementation does not follow, a member of a
  type stating a refinement, or a destructor that runs code of the program is
  not followed, and a handler that names such a parameter is refused.
- A reference to anything but a class object, and a pointer, stay refused
  where the block names them.
- An object thrown by a call holds values no fact describes, whatever the
  callee's body throws: a contract does not state what a function throws.
