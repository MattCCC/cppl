# RFC 0029: Derived-to-base conversion to a base holding only data

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (Contracts status, "Base classes: multiple, virtual, downcasts"). This RFC covers a chain of single, non-virtual bases holding only
data. Later work, described in `docs/STATUS.md` ("Verified base conversion"),
models the members of multiple, virtual and nonvirtual polymorphic bases by the
declaration of each member rather than by position, and admits member functions
of and on such classes; constructors and destructors of bases are RFC 0027 and
RFC 0028. The implementation now uses the selected declaration for value
projections as well as storage paths. Distinct fields can share a spelling.
Clang rejects ambiguous lookup. A direct const reference to a nonempty
base of a named const local can reuse its paths when every base field
has the same position in both lists. Direct branches that each inherit
the same integer record and add no fields or methods can hold separate
nonvirtual copies. Clang's two implicit conversions identify the branch
and field (`TRUST.md` TCB-OBJ-013). A nonfinal polymorphic class with a
virtual base, mixed virtual and nonvirtual copies and a base that is a
template specialization remain outside this model (`SPEC.md` CLASS-015).

## Summary

A class whose one base is not virtual, holds only data and declares no
constructor, destructor or virtual function, where neither class declares a
virtual function and no member of the class has a base member's name, has the
base's members first among its own, and so does a chain of such bases. A
member of the base is then the same component of the base and of the derived
class, at the same position, so a base member read or written through a
derived object is that object's member, and the base subobject a conversion to
a reference to the base designates is the object's first members (C++
[class.derived], [conv.ptr], [expr.static.cast]). No term, rule or axiom is
added.

## Motivation

The verified subset (RFC 0022) refused CONSTRUCT-148: a record with a base was
not decomposed at all, since its members alone leave the base's storage out,
so a derived object could not be read, written or handed to a function taking
its base. A data-only base that factors members common to several classes is
ordinary C++.

## Goals

- Read and write a base member through a derived object, in a body and in a
  contract.
- Hand a derived object to a `const Base&` parameter, implicitly or by a cast
  to the reference.
- Initialize a derived aggregate whose base is given its own braces.
- Refuse every base, and every use of one, the model does not follow, by name.

## Non-goals

- Multiple, virtual and polymorphic bases, and bases that construct or
  destroy.
- Pointer upcasts, copies of a base subobject and slicing.
- Calls of a base's member functions on a derived object, and the member
  functions and constructors of a class whose base holds data, whose implicit
  object the receiver model still takes as its own members only.
- A derived object handed as its base to a call that may write it: through a
  mutable reference to the base, by unsafe code, or by a write through another
  argument, the implicit object or a pointer that the alias model does not keep
  apart from the derived object.

## Proposed syntax

None.

## Static semantics

The data members of a record with a prefix base are the base's, in their own
order, then its own (`record_fields`). Every consumer of a record's members --
its representation's components, the places it is tracked as, its aggregate
initialization, its copies -- reads that
one list, so a member's position is the same wherever it is counted: a base
member's position in its own class is its position in every class deriving
from it, and a derived class's own member stands after the base's.

A member access through a derived object resolves to the derived object's
place for that member, by position, or, for a value, to the component of that
name, which is unique. A conversion of a derived object to its base is the
base's value assembled from the object's first components, which the obligation
layer binds as any assembled value (TRUST.md TCB-AGGREGATE-001). A cast to a
reference to the base is the conversion Clang puts beneath it; a cast to the
base by value copies it and is refused. Handed by reference, the assembled
value is no place of the caller's, so the callee's contract describes the base
at the value the call was made with; that is its value after the call only
where the call writes none of the derived object, so a call that may write the
base, by its own reference or by unsafe code, or whose writes the alias model
does not keep apart from the derived object's places, is refused
(`handed_upcast` in `clang/src/base_subobjects.cpp`, `clang/src/calls.cpp`). An
aggregate initializer's first element initializes the base and must be braced;
the derived class's own members follow.

## Runtime semantics

Unchanged.

## C++ interoperability

Every class keeps its base, its layout and its symbols; only the contracts
leave.

## Safety

The model is a prefix of members, not a layout: it is sound where every
combination of member values is an object of the class, which holds of a
non-polymorphic chain of data members, and where each member has one place.
A second or virtual base would need storage the prefix does not hold, a
polymorphic one a dispatch the model does not read, a constructing or
destroying one code the model does not run, and a shadowing member two members
one name, so each is refused. A pointer to the base designates storage no
capability names, and a base a call may write would need the call's post-state
to reach exactly the prefix, so both stay refused: a base handed by reference
keeps the value it was handed with only where nothing the call writes may be
any place of the derived object, which the common alias model decides, without
a type-based argument.

## Trust impact

The prefix and its consumers are correspondence code in the Clang bridge
(`TRUST.md` TCB-OBJ-013). No rule or axiom.

## Erasure

The contracts leave and nothing takes their place (`e2e_base_conversion`).

## Diagnostics

A record whose base is not a prefix base is refused as `'T' is not decomposed:
its base subobject is not modeled: <reason>`, the reason naming the second, the
virtual or the non-data base, or the shadowing member. A base initialized
without braces, a base's member function and the other uses are refused where
they are written; a member function or constructor of a class whose base holds
data is refused as its implicit object, as before.

## Alternatives considered

A base component holding the base as a nested record would keep the base's own
type, but make every access through the derived object take one more step than
Clang's member expression shows, and every consumer of a record's members
follow it; the prefix keeps one list.

## Drawbacks

A derived class whose own member has a base member's name is refused, though
C++ resolves the name.

## Testing strategy

`e2e_base_conversion` drives every accepted form in C++17, 20 and 23 with its
runtime output and erasure, with a refused twin in `negative_refused_twins`;
`negative_base_conversion` pins each refusal with its diagnostic;
`e2e_safety_subset` the construct CONSTRUCT-148 with its refused twin; the
`base-prefix-*` mutation entries each check.

## Compatibility

Programs that were refused may now verify. A class with a data-less,
non-polymorphic base is now decomposed by its members.

## Unresolved questions

How a derived class's member functions and constructors take a base holding
data as part of their object, how a
call of a base's member function on a derived object hands it the prefix, and
how a call that may write a base hands its post-state back to the derived
object's places (a group of places, as `TCB-AGGREGATE-002` takes a struct,
restricted to the prefix).
