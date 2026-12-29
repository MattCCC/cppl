# The object a pointer parameter designates, in a contract

Accepted for C++L 1.2.0. STORAGE-013 specifies the form; CONTRACT-024,
VERIFIED-037 and VERIFIED-039 remain the clause order, the capabilities and
the alias model it rests on.

A function that takes a pointer could say that the object may be read or
written, and nothing about what it holds:

```cpp
verified void raise(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    ++*p;
}
```

The postcondition was refused, as every dereference in a clause was, so a
caller learned nothing of the object from a call, and a callee could
require nothing of it.

## The form

`*p` is read in a clause where `p` is a pointer parameter to one integer
or `bool` object, the function is no member and no template, and a
precondition clause states `readable(p)` of that one object, with no count
and under no condition. A precondition reads it only after that clause,
since a clause is well defined under the clauses before it. A
postcondition reads what the function leaves under `writable(p)` too,
because an object the function may write holds what it wrote; what the
call found there is spoken of, in a precondition or as `old(*p)`, only
where the object may be read.

A member or an element reached through the pointer, a pointer that is no
parameter, an enumeration, a pointer to a pointer and a clause that states
the capability itself are not read. Each stays the dereference it was,
refused.

## Why a value of its own

A pointer is a value, and the storage it designates belongs to the caller,
so `*p` is no term over the values the parameters hold. The model already
has what is needed: a parameter taken by reference has a value where the
call is made and another where the function returns, a precondition reads
the first, a postcondition the second, and `old` the first again. `*p`
is read as one more such parameter, standing after the parameters the
function writes and after the truth values its contract states (RFC
0073). Nothing in the kernel, the obligations or the interface format
changes: a contract that speaks of an object has one more parameter in its
statement.

## In the body

The object is a place of the body before its first statement, bound to
that parameter. It has to be there from the start: a place formed where
the body first dereferences the pointer would miss every write made
before, through another pointer that may designate the same object. Every
such write, and every call or unsafe block that may reach the object,
leaves the place unknown, as the alias model has it; two pointer
parameters are never supposed to designate different objects. Where the
function returns it hands back what the place holds.

## At a call

The calling body hands the value its own place of the object holds, and
its place takes the version the callee's postcondition describes, exactly
as a place handed by reference does: one place has one value after the
call however many arguments name it. The argument is a pointer parameter
of the calling function, whose object the body can hold as a place. A
call that hands any other pointer, or stands in a clause, is refused.

## Across units

The value is a parameter of the contract's statement, which the
verification interface records. A unit that declares the function without
the clause that speaks of the object declares another contract, and is
refused as for any other difference.

## Limits

Only one integer or `bool` object is spoken of. Records, arrays, sized
capabilities and capabilities held only where the pointer is not null are
not read, nor are member functions and templates. A callee's postcondition
about two objects holds only what its body proves with the two pointers
possibly equal: no clause states two pointers apart. Each limit refuses
programs that are correct; none accepts one that is not.
