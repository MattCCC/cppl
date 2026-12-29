# Reference members a destructor writes through

Accepted for C++L 1.2.0. CLASS-044 specifies the form; CLASS-020 and EXCEPT-001
remain where a destructor runs, and CLASS-015 what stays refused.

A destructor could be verified and run wherever its local's lifetime ends, at
the end of a block, at a jump out of it and while an exception passes. What it
could change was its own object, which is gone when it returns. The one use a
destructor has for a caller, restoring something the caller owns, was outside
the model, because the class has to hold a reference to it:

```cpp
struct Reset {
    unsigned& place;

    verified explicit Reset(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Reset()
        ensures (place == 0u)
    {
        place = 0u;
    }
};

verified unsigned restored()
    ensures (result == 0u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        throw 5;
    } catch (...) {
    }
    return x;
}
```

A reference member was refused with its class: it designates storage outside
the object that may be any place. This RFC follows it where the place is known.

## The class

A guard is a class that is no union and no template, has no base, and holds
nothing but lvalue references, each to one integer or `bool` object that is
neither `const` nor `volatile` and whose type states no refinement. It has no
place of its own: no value of the class is ever stated, copied or compared, so
nothing has to say what a reference is as a value.

A class that holds a reference beside another member is not a guard and stays
refused. Its objects would be values a reference hides in.

## The constructor

Every constructor of a guard is defined in the unit, is no copy and no move,
delegates to none, and initializes each member with exactly one parameter it
takes by lvalue reference to the member's type. It names that parameter nowhere
else. The constructor therefore does nothing with the object but remember
where it is, and its contract has nothing to say of it. The check is a count
of names in the definition, not a proof.

## The destructor

Only the destructor names a member. In its contract `place` is the object the
member designates: what the destructor finds in a precondition, what it leaves
in a postcondition, and what it found in `old(place)`. CLASS-005 keeps a
destructor's postcondition from its own members, whose lifetimes have ended;
the object a member designates is no member and outlives the guard.

The value is one the destructor takes beside the places of its object, as it
would take the object by reference (the form of RFC 0074 for a pointer
parameter). Inside the body it is a place. Two members may designate one object
for all the destructor knows, so a write through one leaves the other at a
value nothing states, and a destructor of two members states what it wrote
last.

## The local

A local of a guard is declared by a block or by the initializer of an `if` or
`for`, outside the body of every loop and lambda, in a body that runs no unsafe
code. Each argument the constructor binds names a variable or a parameter of
the function, directly or through a local reference, which the body holds as
one integer or `bool` of a type stating no refinement. No two members are
bound to one variable. The body records the binding, and `guard.place` names
the variable from there on.

Wherever the local's lifetime ends the body owes the destructor's precondition
over what the bound variables hold there, hands each, and takes back the value
the postcondition describes. Whatever else may be one of them, another
reference parameter of the function, holds a value nothing states afterwards.
The order is that of CLASS-020: the local declared last first, and after the
returned value is taken.

## Limits

A reference to `const`, to a class, an array or a floating-point object; a
reference in a class with a base or with another member; a constructor that
reads, writes or passes on what it binds; a member function other than the
destructor that names a member; a guard that is a temporary, a parameter, a
member, an element, a copy, an argument or a returned value; a local declared
in a loop's body or a lambda's; an argument that is a member, an element or a
pointee written where the guard is declared; and a class template are refused
by name. A destructor of several members cannot state what it wrote through
any but the last.
