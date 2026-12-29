# Reference parameters stated to be different objects

Accepted for C++L 1.2.0. STORAGE-012 specifies the form; STORAGE-002 and
SPEC §12.10 remain the alias model it refines.

Two reference parameters may designate one object, so a write through one
leaves the other unknown. A function that needs them apart has had no way
to say so:

```cpp
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
```

## The form

`&a != &b` is read as a conjunct of a precondition that is a plain C++
condition, between two lvalue reference parameters to one scalar type, in
a function that is no member and no template. Two live scalar objects of
one type at different addresses share no storage, which is all the body
is allowed to conclude, and only for the pairs stated.

Every other address-of stays refused (CONSTRUCT-022). In particular the
negation, `==`, an order, a disjunct, an arm of `?:`, the consequent of an
implication and a postcondition are not read: each would let a contract
suppose or claim something no call is made to owe.

## Why a truth value of its own

An address is no value the model holds, and a proposition over the
parameters' values cannot say which objects they are: stated over values,
`&a != &b` would let the kernel conclude that the values differ. A fact
kept outside the proposition language would have to be trusted at every
call, and would be invisible in the statement an interface records.

The conjunct is therefore read as a truth value the function takes beside
its parameters. Every clause of the contract is stated over it, the
precondition requires it, and the body supposes it with the rest of the
precondition. Nothing is added to the kernel: a call owes the precondition
as it owes any other, at the value the calling body hands for it.

## At a call

The calling body hands `true` where it shows the two arguments to be
different objects, and `false` everywhere else. Two arguments that name
two different locals of that body, variables or by-value parameters, are
different objects wherever the call stands. Beyond that, `false` is what
the call is built with, and is replaced only where the body follows the
call as a step of its own, which it does where the callee may write what
it is handed, and its alias model keeps the two places apart. A call the
lowering does not follow that far, a default argument among them,
therefore owes a precondition it cannot meet, and is refused. A caller
whose own precondition states two of its reference parameters apart hands
them on as such.

## Across units

The truth values are part of the contract's statement. A unit that
declares the function without the conjunct declares another contract than
the one verified, and its import is refused; two declarations in one unit
that disagree are refused as well. The program run is unchanged: it takes
the parameters the function declares and compares no addresses.

## Limits

Records, arrays, rvalue references, member functions and templates are
not read. A temporary is a different object from every place of the
calling body, but nothing is shown of it, and a callee that writes nothing
is shown apart only two named locals. Each limit refuses programs that are
correct; none accepts one that is not.
