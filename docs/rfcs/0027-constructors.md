# RFC 0027: Verified constructors and construction

## Status

Accepted, implemented for constructors of classes whose members are tracked
scalars, arrays and classes of them, and whose direct bases are nonvirtual and
not polymorphic. Delegation to another constructor of the class and initialization
of a base by a constructor are implemented for verified constructors defined in the
translation unit (`SPEC.md` CLASS-019; "Delegation and base construction" below).
Inherited constructors, members whose class provides a constructor, copy and move
constructors, construction of virtual or polymorphic bases and exceptions escaping a
constructor remain refused (`SPEC.md` CLASS-015). Destructors are RFC 0028. The
maturity is `docs/STATUS.md`, "Verified constructors".

## Summary

A verified constructor is verified against its contract like a member function
(RFC 0018), with its object's places entering with no value (`SPEC.md`
CONTRACT-011, CLASS-004). Its members are initialized in the order C++ runs
them: each data member in declaration order from its mem-initializer, else from
a default member initializer that is a constant of its type, else not at all;
then the body. A member of class or array type a braced list initializes takes
each of its members from the list as a local of its type does, one the list
leaves out from its default member initializer, else the zero of its type. Each place carries the `DEFINEDBEHAVIOR-010` flag a
default-initialized local does, false at entry, so a read before the place's
initialization owes an assignment nothing made, and a refined member owes its
predicate where it is initialized (REFINEOBL-007). What a construction
initializes is its summary: the members a mem-initializer or a default member
initializer gives a value, and those the body may write. The constructor owes
each of them assigned at every normal return, and its postcondition may read
no other. A construction in a verified body is a call whose implicit object is
the new object's places: the caller owes the precondition, supposes the
postcondition, and every member outside the summary keeps a flag false. No
term, rule or axiom is added.

## Motivation

The verified subset (RFC 0022) refused CONSTRUCT-062 and CONSTRUCT-140, and a
class with a constructor could not be used in a verified body at all: a local
of one was refused where it was default-initialized, since nothing said what the
constructor left. Classes that establish their members in a constructor are
ordinary C++, and refined members, whose predicate a class relies on, are most
naturally established there.

## Goals

- Verify a constructor against its contract in C++ initialization order.
- Charge a refined member's predicate where it is initialized.
- Let a caller construct an object and suppose the postcondition, without ever
  supposing initialized a member the constructor did not initialize.
- Refuse every construction whose meaning the model does not follow, by name.

## Non-goals

- Inherited construction, and construction of virtual or polymorphic bases.
- Members whose class declares a constructor, and copy and move constructors.
- Exceptions escaping a constructor (modeled since 1.2.0, `docs/STATUS.md`).
- Destructors and the end of an object's lifetime.
- Construction of a temporary, an array element or a member in place.

## Proposed syntax

None. `verified` before a constructor, after any specifiers, is read as it is
before any member function, with the clauses before the mem-initializers
(`GRAMMAR.md` 38, `SPEC.md` WORD-017):

```cpp
struct Span {
    unsigned low;
    unsigned high;

    verified Span(unsigned base, unsigned width)
        expects (base <= 1000u && width <= 1000u)
        ensures (low == base && high == base + width)
        : low(base), high(low + width)
    {
    }
};
```

## Static semantics

The constructor is lowered with one reference parameter per scalar place of its
object, before its written parameters, as a member function's object is. None
of them is supposed to satisfy its refinement at entry, and its precondition
may read none of them. The places enter with flags false; the planned
initializations write them in declaration order, each charged its declared
type; then the body is lowered as any verified body.

The summary is decided from the definition: the places a mem-initializer or a
default member initializer writes, and every place the body may write. Each is
owed assigned at every normal return, as a definedness obligation. A refined
place outside the summary is charged its predicate at the return, which fails,
since nothing gave it a value. The postcondition reads only places of the
summary, and none of them under `old(...)`: no member holds a value on the
constructor's entry, so `old(member)` names none (CONTRACT-011), while `old` of
a parameter is the value passed.

At a construction `T t(a);`, `T t{a};`, `T t = T(a);` or `T t;`, the caller
plans the same summary from the same definition. The call passes `t`'s places,
entering at values nothing states, and takes each back at a fresh version of
which the postcondition is supposed. A place of the summary is assigned; any
other place has a flag false. A constructor with no definition in the unit has
an empty summary.

### Delegation and base construction

A delegating constructor and a base initializer that names a constructor are calls
(`SPEC.md` CLASS-019). The constructor called is verified and defined in the
translation unit. Its places are matched to the places of the object under
construction by their declarations. The caller owes its precondition, supposes its
postcondition and takes as initialized exactly the places the called constructor's
summary guarantees; a place it leaves is owed by the caller or keeps a false flag. An
argument is a scalar expression over the constructor's own parameters, without side
effects or a read of the object under construction. A default argument is admitted where
it is such an expression. A chain of
delegation has at most 32 steps.

A direct base that is nonvirtual and not polymorphic is initialized before the
members, in declaration order. Its initializer is a braced list for an aggregate, the
value initialization `B()` or `B{}` of a class without a provided constructor, or such
a call. A base whose class provides a constructor is named in the mem-initializer
list; the implicit call of a provided default constructor is refused.

A default member initializer that is not a constant is evaluated where C++ evaluates
it, for a scalar member of the class itself, with the members initialized before it
available. A constructor defaulted on its first declaration initializes member by
member.

## Runtime semantics

Unchanged. The constructor, its mem-initializers and its body run as written.

## C++ interoperability

A verified constructor is the constructor the program declares, with the same
signature, mangling and inline status. A construction in unverified code is
ordinary C++; one in a verified body of a class whose constructor is not
verified is refused, as a call to an unverified function is.

## Safety

The summary decides only what a caller may read: a member in it is owed assigned
at the constructor's own return, so a summary that claimed a member the
constructor does not assign is refused where the constructor is verified. A
member outside it is indeterminate at the caller, and reading it owes a write
first. An exception escaping a constructor would end construction with no
normal post-state, so a `throw` or `try` in the definition, a function-try-block
and a call to any function that may end by an exception are refused. During
construction the object's dynamic type is the constructor's class, which the
dispatch model does not follow, so a virtual call on the object under
construction, and any member call on it in a polymorphic class, are refused.

## Trust impact

The initialization order and the summary are correspondence code in the Clang
bridge (`TRUST.md` TCB-OBJ-011), and the analysis of which functions may end by
an exception is in elaboration. Neither adds a rule or an axiom.

## Erasure

The contracts leave and nothing takes their place: each constructor keeps its
signature, mem-initializers and body (`fixtures/equivalence/constructors.cpp`).

## Diagnostics

Each refusal names what it refuses: `verified constructor 'T::T' is not
verified by this implementation: ...` with the construct and the rule it cites,
and the definedness obligations state where the read or the return stands: a
member read before its initialization, a member its constructor left
uninitialized, and a member the constructor initializes not assigned on every
path by which it returns.

## Alternatives considered

Supposing every member initialized after a construction would let a caller read
an indeterminate value as if it held one. Requiring every member to be
initialized would refuse ordinary constructors that leave a member for the
caller to assign. Stating the summary as a contract clause would add syntax
for what the definition already shows.

## Drawbacks

The body's part of the summary is syntactic: a member the body writes only
through a call is outside it, so a caller may not read it, which is
conservative.

## Testing strategy

`e2e_constructors` drives every accepted form in C++17, 20 and 23 with its
runtime output and erasure; `negative_constructors` pins each refusal with its
diagnostic; `e2e_safety_subset` the constructs CONSTRUCT-062 and CONSTRUCT-140
with their refused twins; `e2e_erasure_equivalence` the code and symbols; the
`constructor-*` mutation entries each check.

## Compatibility

Programs that were refused may now verify. The message for a local of a class
whose constructor is not verified changes to the refusal of a call to an
unverified function.

## Unresolved questions

How a constructor's summary crosses a translation-unit boundary, and how virtual
and polymorphic bases are constructed.
